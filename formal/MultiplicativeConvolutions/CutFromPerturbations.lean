import MultiplicativeConvolutions.CutProjectedWeight
import MultiplicativeConvolutions.OneColumnPerturbation
/-! The cut consists of precisely the existing target columns contained in the current differential image. The one-column perturbation argument produces the hidden-plane rank correction and the required weighted finite inequality. -/
noncomputable section
namespace MultiplicativeConvolutions.CutFromPerturbations
open Set Module
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.CutProjectedWeight
open MultiplicativeConvolutions.CutCoordinateDeficiency MultiplicativeConvolutions.CutKernelDimensions
open MultiplicativeConvolutions.OneColumnPerturbation MultiplicativeConvolutions.EuclideanKernelProjection
open scoped Classical
variable {I : Type*} [Fintype I] {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
def cutRank (A : I→W) (S : Finset I):=finrank ℝ (Submodule.span ℝ (A '' (S : Set I)))
def atCoord (V : Submodule ℝ (E I)) (i : I) : V→ₗ[ℝ]ℝ:=(LinearMap.proj i).comp (coords.toLinearMap.comp V.subtype)
theorem exists_cut (A : I→W) (V : Submodule ℝ (E I)) (T : V→ₗ[ℝ]W) (w : I→ℝ) (hw : ∀ i,w i≤1)
    (hp : ∀ j,A j∉T.range→∃ (B : V→ₗ[ℝ]W) (t : ℝ),t≠0 ∧
      (∀ x,B x=T x+(t*atCoord V j x) • A j) ∧ finrank ℝ B.range≤finrank ℝ T.range ∧
      ∀ i,A i∈T.range→A i∈B.range) :
    ∃ S : Finset I,cutRank A S≤finrank ℝ T.range ∧
      (cutRank A S:ℝ)+weight w Sᶜ≤finrank ℝ T.range+L w V:=by
  let S:=Finset.univ.filter (fun i=>A i∈T.range)
  let R:=(restriction Sᶜ).domRestrict V
  have hS (i) : i∈S ↔ A i∈T.range:=by simp [S]
  have hout (j : ↥(Sᶜ)) : A j.val∉T.range:=fun hj=>(Finset.mem_compl.mp j.property) ((hS j.val).mpr hj)
  have hk : T.ker≤R.ker:=by
    intro v hv
    apply funext
    intro j
    obtain ⟨B,t,ht,h,hr,_⟩:=hp j.val (hout j)
    exact kernel_vanishes T B (atCoord V j.val) (A j.val) ht h (hout j) hr v hv
  have hs : Submodule.span ℝ (A '' (S : Set I))≤(T.domRestrict R.ker).range:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have ha:=(hS i).mp hi
    obtain ⟨v,hv⟩:=ha
    have hR : v∈R.ker:=by
      apply funext
      intro j
      obtain ⟨B,t,ht,h,hr,hb⟩:=hp j.val (hout j)
      exact solution_vanishes T B (atCoord V j.val) (A j.val) ht h (hout j) hr v (hv ▸ hb i ((hS i).mp hi))
    exact ⟨⟨v,hR⟩,hv⟩
  have hdim:=rank_cost T R _ hk hs
  change cutRank A S+finrank ℝ R.range≤finrank ℝ T.range at hdim
  have hreal : (cutRank A S:ℝ)+finrank ℝ R.range≤finrank ℝ T.range:=by exact_mod_cast hdim
  have hweight:=weight_and_rank V Sᶜ w hw
  change weight w Sᶜ≤L w V+finrank ℝ R.range at hweight
  exact ⟨S,by omega,by linarith only [hreal,hweight]⟩
end MultiplicativeConvolutions.CutFromPerturbations
