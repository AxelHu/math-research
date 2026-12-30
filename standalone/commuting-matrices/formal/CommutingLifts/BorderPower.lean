module
public import CommutingLifts.PencilBlock

/-!
# Ideal order of a block determinant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

variable {I : Ideal R}

omit [Fintype κ] [DecidableEq κ] in
theorem product_power (f : κ → R) (s : Finset κ) (h : ∀ i ∈ s, f i ∈ I) :
    ∏ i ∈ s, f i ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Ideal.mul_mem_mul (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [DecidableEq ι] [DecidableEq κ] in
theorem remaining {p : κ → Prop} [DecidablePred p]
    (g : {x // ¬p x} → ι) (hg : Function.Injective g) :
    Fintype.card κ - Fintype.card ι ≤ (Finset.univ.filter p).card := by
  have h := Fintype.card_le_of_injective g hg
  rw [Fintype.card_subtype_compl, Fintype.card_subtype] at h
  rw [tsub_le_iff_right] at h ⊢
  exact h.trans_eq (Nat.add_comm _ _)

theorem lower_right_power (P : Matrix ι ι R) (A : Matrix κ ι R) (B : Matrix ι κ R)
    (E : Matrix κ κ R) (hE : ∀ i j, E i j ∈ I) :
    (fromBlocks P B A E).det ∈ I ^ (Fintype.card κ - Fintype.card ι) := by
  rw [det_apply']
  apply sum_mem
  intro σ _
  rw [Fintype.prod_sum_type]
  apply Ideal.mul_mem_left
  apply Ideal.mul_mem_left
  let p := fun j : κ => (σ (Sum.inr j)).isRight = true
  have f (j : {x // ¬p x}) : (σ (Sum.inr j.val)).isLeft = true := by
    have h := j.property
    unfold p at h
    cases e : σ (Sum.inr j.val) with
    | inl i => rfl
    | inr i => rw [e] at h; exact (h rfl).elim
  let g : {x // ¬p x} → ι := fun j => (σ (Sum.inr j.val)).getLeft (f j)
  have hg : Function.Injective g := by
    intro i j h
    have hh := congrArg (Sum.inl : ι → ι ⊕ κ) h
    simp only [g, Sum.inl_getLeft, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq] at hh
    exact Subtype.ext hh
  rw [← Finset.prod_filter_mul_prod_filter_not _ p]
  apply Ideal.mul_mem_right
  apply Ideal.pow_le_pow_right (remaining (p := p) g hg)
  apply product_power
  intro j hj
  have hσ : (σ (Sum.inr j)).isRight = true := (Finset.mem_filter.mp hj).2
  rw [← Sum.inr_getRight _ hσ, fromBlocks_apply₂₂]
  apply hE

theorem border_power (P : Matrix ι ι R) (A : Matrix κ ι R) (B : Matrix ι κ R)
    (E : Matrix κ κ R) (hE : ∀ i j, E i j ∈ I) (h : IsLeftRegular P.det) :
    (A * P.adjugate * B + P.det • E).det ∈
      Ideal.span {P.det ^ (Fintype.card κ - 1)} * I ^ (Fintype.card κ - Fintype.card ι) := by
  by_cases hk : Fintype.card κ = 0
  · simp [hk]
  apply Ideal.mem_span_singleton_mul.mpr
  refine ⟨_, lower_right_power P (-A) B E hE, h ?_⟩
  change P.det * (_ * _) = P.det * _
  rw [border_identity, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card κ)]

end Plane

end
end CommutingLifts
