module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max

/-!
# The step matrix of a complete symmetric operator on selected exterior slots
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TruncatedFlags

open Finset
open scoped Classical

/-- Rows index target levels and columns index source levels. -/
def stepMatrix {ι : Type*} (s t : ι → ℕ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if t i ≤ s j then 1 else 0

namespace Step

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s t : ι → ℕ}
    (hd : (stepMatrix s t).det ≠ 0)
include hd

theorem source_inj : Function.Injective s := by
  intro i j h
  by_contra hij
  exact hd (Matrix.det_zero_of_column_eq hij (by intro k; simp [stepMatrix, h]))

theorem covered (j : ι) : ∃ i, t i ≤ s j := by
  by_contra! h
  exact hd (Matrix.det_eq_zero_of_column_eq_zero j fun i => by
    simp [stepMatrix, not_le.mpr (h i)])

theorem separates (j k : ι) (h : s j < s k) : ∃ i, s j < t i ∧ t i ≤ s k := by
  by_contra! he
  refine hd (Matrix.det_zero_of_column_eq (ne_of_apply_ne s h.ne) ?_)
  intro i
  have equiv : t i ≤ s j ↔ t i ≤ s k :=
    ⟨fun a => a.trans h.le, fun a => le_of_not_gt fun b => (he i b).not_ge a⟩
  simp only [stepMatrix, Matrix.of_apply, equiv]

theorem match_one (j : ι) :
    ∃ i, t i ≤ s j ∧ ∀ k, s k < s j → s k < t i := by
  let lower := univ.filter fun k => s k < s j
  by_cases h : lower.Nonempty
  · obtain ⟨k, hk, hmax⟩ := exists_max_image lower s h
    obtain ⟨i, hi, hi'⟩ := separates hd k j (mem_filter.mp hk).2
    exact ⟨i, hi', fun a ha => (hmax a (mem_filter.mpr ⟨mem_univ _, ha⟩)).trans_lt hi⟩
  · obtain ⟨i, hi⟩ := covered hd j
    exact ⟨i, hi, fun k hk => False.elim (h ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩)⟩

theorem intervals :
    ∃ f : Equiv.Perm ι, (∀ i, t (f i) ≤ s i) ∧
      Pairwise (fun i j => Disjoint (Icc (t (f i)) (s i)) (Icc (t (f j)) (s j))) := by
  choose f ha hb using match_one hd
  have disj : Pairwise (fun i j => Disjoint (Icc (t (f i)) (s i)) (Icc (t (f j)) (s j))) := by
    intro i j hij
    rw [disjoint_left]
    intro a hi hj
    obtain ⟨i₁, i₂⟩ := mem_Icc.mp hi
    obtain ⟨j₁, j₂⟩ := mem_Icc.mp hj
    rcases lt_or_gt_of_ne ((source_inj hd).ne hij) with h|h
    · exact (hb j i h).not_ge (j₁.trans i₂)
    · exact (hb i j h).not_ge (i₁.trans j₂)
  have inj : Function.Injective f := by
    intro i j hij
    by_contra h
    apply disjoint_left.mp (disj h) (mem_Icc.mpr ⟨le_rfl, ha i⟩)
    rw [hij]
    exact mem_Icc.mpr ⟨le_rfl, ha j⟩
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ha, disj⟩


/-- The available intervals are disjoint in [0, l). -/
theorem budget (l : ℕ) (h : ∀ i, s i < l) :
    (∑ i, s i) + Fintype.card ι ≤ (∑ i, t i) + l ∧ (∑ i, t i) ≤ ∑ i, s i := by
  obtain ⟨f, hf, disj⟩ := intervals hd
  let spans := fun i => Icc (t (f i)) (s i)
  have sub : univ.biUnion spans ⊆ range l := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact mem_range.mpr ((mem_Icc.mp hi).2.trans_lt (h i))
  have bound := card_le_card sub
  rw [card_biUnion (fun i _ j _ hij => disj hij), card_range] at bound
  have add : ∑ i, ((spans i).card + t (f i)) = ∑ i, (s i + 1) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [spans, Nat.card_Icc]
    have := hf i
    omega
  have left := sum_le_sum (s := univ) (fun i _ => hf i)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp f t, sum_const,
    card_univ, smul_eq_mul, mul_one] at add
  rw [Equiv.sum_comp f t] at left
  exact ⟨add.symm.le.trans ((Nat.add_comm _ _).le.trans (Nat.add_le_add_left bound _)), left⟩

end Step

end TruncatedFlags

end
end CommutingLifts
