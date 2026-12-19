import ProductFibres.ConstantRankFiber
import Mathlib.LinearAlgebra.Projection
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic

/-! A C¹ injection on a nonempty open patch has an injective differential
at some point. Choose a point of maximal derivative rank, split strictly
along its linear kernel and image, then use the verified local fibre
argument to exclude a nontrivial kernel. -/
noncomputable section
namespace ProductFibres.ImmersionFromInjective
open Set Filter Topology Module
open ConstantRankFiber
open scoped Topology

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
theorem maximum_derivative_rank_attained (f : X→Y) {S : Set X} (hS : S.Nonempty) :
    ∃ x∈S,∀ y∈S,finrank ℝ (fderiv ℝ f y).range≤finrank ℝ (fderiv ℝ f x).range := by
  let R (x : S) := finrank ℝ (fderiv ℝ f (x:X)).range
  have hB : Set.range R ⊆ Set.Iic (finrank ℝ X) := by
    rintro n ⟨x,rfl⟩
    exact LinearMap.finrank_range_le _
  have hF := (Set.finite_Iic (finrank ℝ X)).subset hB
  letI : Nonempty S := hS.to_subtype
  obtain ⟨x,hx⟩ := (Set.range_nonempty R).csSup_mem hF
  refine ⟨x,x.2,fun y hy=>?_ ⟩
  change R ⟨y,hy⟩≤R x
  rw [hx]
  exact le_csSup hF.bddAbove (mem_range_self _)

theorem injective_fderiv_somewhere_of_injOn (f : X→Y) {S : Set X}
    (hS : IsOpen S) (hSn : S.Nonempty) (hf : ContDiffOn ℝ 1 f S)
    (hInj : Set.InjOn f S) :
    ∃ x∈S,Function.Injective (fderiv ℝ f x) := by
  classical
  obtain ⟨x₀,hx₀,hMax⟩ := maximum_derivative_rank_attained f hSn
  let D := fderiv ℝ f x₀
  by_cases hD : Function.Injective D
  · exact ⟨x₀,hx₀,hD⟩
  let P := D.ker
  let Q := D.range
  haveI : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr
    (fun hP=>hD (LinearMap.ker_eq_bot.mp hP))
  obtain ⟨E,hE⟩ := Submodule.exists_isCompl P
  obtain ⟨R,hR⟩ := Submodule.exists_isCompl Q
  letI : ContinuousSMul ℝ P := by
    dsimp [P]
    infer_instance
  letI : ContinuousSMul ℝ E := inferInstance
  letI : ContinuousSMul ℝ (P×E) := inferInstance
  let e : (P×E)≃L[ℝ] X := (P.prodEquivOfIsCompl E hE).toContinuousLinearEquiv
  let L : Y→L[ℝ] Q := (Q.linearProjOfIsCompl R hR).toContinuousLinearMap
  let M : E→ₗ[ℝ] Q := D.toLinearMap.rangeRestrict.comp E.subtype
  have hL (w : X) : L (D w)=⟨D w,⟨w,rfl⟩⟩ :=
    Submodule.linearProjOfIsCompl_apply_left hR ⟨D w,⟨w,rfl⟩⟩
  have hMinj : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    have hDz : D (z:X)=0 := congrArg Subtype.val hz
    have h0 : (z:X)=0 := (Submodule.disjoint_def.mp hE.disjoint) (z:X) hDz z.2
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext h0)
  have hMsurj : Function.Surjective M := by
    rintro ⟨y,w,rfl⟩
    let z := e.symm w
    refine ⟨z.2,Subtype.ext ?_⟩
    change D (z.2:X)=D w
    have hw : (z.1:X)+(z.2:X)=w := e.apply_symm_apply w
    calc
      _ = D ((z.1:X)+(z.2:X)) := by rw [map_add,show D (z.1:X)=0 from z.1.2,zero_add]
      _ = _ := congrArg D hw
  let B : E≃L[ℝ] Q := (LinearEquiv.ofBijective M ⟨hMinj,hMsurj⟩).toContinuousLinearEquiv
  let g := f ∘ e
  let z₀ := e.symm x₀
  let T := e ⁻¹' S
  have hz₀ : z₀∈T := by
    change e (e.symm x₀)∈S
    rwa [e.apply_symm_apply]
  have hT : IsOpen T := hS.preimage e.continuous
  have hRange {z : P×E} (hz : z∈T) :
      (fderiv ℝ g z).range=(fderiv ℝ f (e z)).range := by
    have hFz := (hf (e z) hz).contDiffAt (hS.mem_nhds hz)
    have hG : HasFDerivAt g ((fderiv ℝ f (e z)).comp (e : P×E→L[ℝ] X)) z :=
      (hFz.differentiableAt (by norm_num)).hasFDerivAt.comp z e.hasFDerivAt
    rw [hG.fderiv]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.toLinearEquiv)
  have hG₀ : ContDiffAt ℝ 1 g z₀ :=
    ((hf _ hz₀).contDiffAt (hS.mem_nhds hz₀)).comp z₀ e.contDiff.contDiffAt
  have hB (z : E) : L (fderiv ℝ g z₀ (0,z))=B z := by
    have hFz := (hf _ hz₀).contDiffAt (hS.mem_nhds hz₀)
    have hG : HasFDerivAt g ((fderiv ℝ f (e z₀)).comp (e : P×E→L[ℝ] X)) z₀ :=
      (hFz.differentiableAt (by norm_num)).hasFDerivAt.comp z₀ e.hasFDerivAt
    rw [hG.fderiv]
    have he : e (0,z)=(z:X) := by
      change ((0:P):X)+(z:X)=(z:X)
      simp
    change L (fderiv ℝ f (e z₀) (e (0,z)))=_
    rw [he,show e z₀=x₀ from e.apply_symm_apply x₀]
    exact hL z
  have hRank : ∀ᶠ z in 𝓝 z₀,finrank ℝ (fderiv ℝ g z).range≤finrank ℝ Q := by
    filter_upwards [hT.mem_nhds hz₀] with z hz
    rw [hRange hz]
    exact hMax _ hz
  have hGinj : Set.InjOn g T :=
    fun x hx y hy h=>e.injective (hInj hx hy h)
  have H := not_injOn_of_constant_rank (P:=↥P) (E:=↥E) (Y:=Y) (Q:=↥Q)
    g L z₀ T (hT.mem_nhds hz₀) hG₀ B hB hRank
  exact (H hGinj).elim

#print axioms injective_fderiv_somewhere_of_injOn
end ProductFibres.ImmersionFromInjective
