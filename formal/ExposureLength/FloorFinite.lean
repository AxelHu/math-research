import ExposureLength.FloorCount

/-! One sublist preserves the entire zero cone and all members of
an arbitrary finite family of ordinary nonnegative minorants. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ι → E →ₗ[ℝ] ℝ} {G : κ → E →ₗ[ℝ] ℝ} {s t : Finset ι}
variable [FiniteDimensional ℝ E]

def Cost (K : Set E) (R : E → ℝ) (m n : ℕ) :=
  ∀ {σ : Type*} [Fintype σ] (L : σ → E →ₗ[ℝ] ℝ), represents K R L →
    n ≤ activeBudget K R m + Fintype.card σ

theorem finite_delete (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (ha : ∀ j, Minorant K R (G j)) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧
      Cost K R (Fintype.card κ) s.card ∧ ∀ j, Minorant K V (G j) := by
  obtain ⟨s,a⟩ := choose_rows hk hm ha
  obtain ⟨t,ht,hsub,hact,hcov,hc⟩ := a.complete hk hm hr
  obtain ⟨b,_,he,hb⟩ := select_cuts hk hm hr
  obtain ⟨V,hV⟩ := join hm ht hact hcov he
  refine ⟨t ∪ b,V,hV,?_,?_⟩
  · intro σ _ L hL
    exact (Finset.card_union_le t b).trans (Nat.add_le_add hc (hb L hL))
  intro j x hx
  exact ⟨(ha j _ hx).1,a.dominates j _ hx _ (hV.bounds _ hx).1 fun k hk' =>
    (hV.maximum _ hx).1 ⟨k,Finset.mem_union_left _ (hsub hk')⟩⟩

end TangentChains.Minorants
