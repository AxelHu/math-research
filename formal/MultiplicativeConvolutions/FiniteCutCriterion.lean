import MultiplicativeConvolutions.SeparableDifferential
import MultiplicativeConvolutions.AugmentedRankProfiles
import MultiplicativeConvolutions.NonAffineSlopeVariation

/-! Reduce the weighted analytic subspace criterion to the paper's explicit finite cuts for nonaffine separable observations. No general position assumption on the columns or subspaces is needed. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteCutCriterion
open Set Matrix Filter Topology Module
open MultiplicativeConvolutions.SeparableDifferential MultiplicativeConvolutions.AugmentedRankProfiles
open MultiplicativeConvolutions.NonAffineSlopeVariation MultiplicativeConvolutions.CutFromPerturbations
open MultiplicativeConvolutions.WeightedCriterion
variable {I : Type*} [Fintype I] [DecidableEq I] {q : ℕ}
def Cuts (A : Matrix (Fin q) I ℝ) (w : I→ℝ) : Prop:=
  ∀ S : Finset I,cutRank (column A) S<q → (q:ℝ)<cutRank (column A) S+weight w Sᶜ
theorem weighted_of_cuts {Ω : I→Set ℝ} (ho : ∀ i,IsOpen (Ω i)) (hc : ∀ i,IsPreconnected (Ω i))
    (hn : ∀ i,(Ω i).Nonempty) (A : Matrix (Fin q) I ℝ) {φ : I→ℝ→ℝ}
    (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i)) (hna : ∀ i,NonAffine (Ω i) (φ i))
    (w : I→ℝ) (hw : ∀ i,w i≤1) (hcuts : Cuts A w) :
    Condition (nonempty_box hn) (separated A φ) w:=by
  intro V hV
  let T:=restricted A φ V
  obtain ⟨x,hx,hfreeze⟩:=freeze (box Ω) (open_box ho) (nonempty_box hn) (column A) T (continuous_restricted A hf V)
  have hp (j : I) (_ : column A j∉(T x).toLinearMap.range) :
      ∃ (B : V→ₗ[ℝ]E (Fin q)) (t : ℝ),t≠0 ∧
        (∀ v,B v=(T x).toLinearMap v+(t*atCoord V j v) • column A j) ∧
        finrank ℝ B.range≤finrank ℝ (T x).toLinearMap.range ∧
        ∀ i,column A i∈(T x).toLinearMap.range→column A i∈B.range:=by
    obtain ⟨z,hz,hder⟩:=vary_coordinate ho hc hf hna (mem_box.mp hx) hfreeze j
    exact ⟨(T (Function.update x j z)).toLinearMap,deriv (φ j) z-deriv (φ j) (x j),sub_ne_zero.mpr hder,
      change_one A hf V hx j hz.1,hz.2.1.le,hz.2.2⟩
  obtain ⟨S,hr,hs⟩:=exists_cut (column A) V (T x).toLinearMap w hw hp
  have hmax : finrank ℝ (T x).toLinearMap.range≤maxRank (nonempty_box hn) (separated A φ) V:=
    rank_le_max _ _ _ hx
  have hreal : (finrank ℝ (T x).toLinearMap.range:ℝ)≤maxRank (nonempty_box hn) (separated A φ) V:=by exact_mod_cast hmax
  rw [show (fun a b : I=>Classical.propDecidable (a=b))=inferInstanceAs (DecidableEq I) from Subsingleton.elim _ _] at hs
  exact (hcuts S (hr.trans_lt (hmax.trans_lt hV))).trans_le (hs.trans (add_le_add hreal (le_refl (L w V))))
end MultiplicativeConvolutions.FiniteCutCriterion
