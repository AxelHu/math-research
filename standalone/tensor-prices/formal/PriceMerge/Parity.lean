module

public import PriceMerge.Edges

/-!
# The single vacancy and the bound for all proper placements

The odd length of the cycle rules out the alternating mode on
placements with one vacancy. This is the only use of the parity
condition on active orders.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset Fin.CommRing

variable {m : ℕ} [NeZero m]

/-- A full turn counts each site once. -/
theorem tour (e : Fin m → ℝ) (a : Fin m) :
    ∑ j ∈ range m, e (a+j) = ∑ i, e i := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => e (a+j)) m]
  simp only [Fin.cast_val_eq_self]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)

/-- Follow a one-sided inequality until a zero is reached. -/
theorem to_zero (u e : Fin m → ℝ) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, u i ≤ e i + u (i+1)) {b : Fin m} (hb : u b = 0) (a : Fin m) :
    u a ≤ ∑ i, e i := by
  have hpath (k : ℕ) : u a ≤ (∑ j ∈ range k, e (a+j)) + u (a+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ,← add_assoc,add_assoc (∑ j ∈ range k, e (a+j))]
      exact ih.trans (add_le_add le_rfl (h _))
  have hu := hpath (b-a).val
  rw [Fin.cast_val_eq_self,add_sub_cancel,hb,add_zero] at hu
  rw [← tour e a]
  exact hu.trans (sum_le_sum_of_subset_of_nonneg (range_mono (b-a).isLt.le)
    (fun _ _ _ => he _))

/-- On an odd cycle the alternating error over one turn contains
twice the starting value. No missing vertex is needed. -/
theorem around_odd (f e : Fin m → ℝ) (hm : Odd m)
    (h : ∀ i, |f i + f (i+1)| ≤ e i) (a : Fin m) :
    2 * |f a| ≤ ∑ i, e i := by
  have hpath (k : ℕ) :
      |f a - (-1)^k * f (a+k)| ≤ ∑ j ∈ range k, e (a+j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.cast_succ,← add_assoc,pow_succ]
      have he : |(-1 : ℝ)^k * (f (a+k) + f (a+k+1))| ≤ e (a+k) := by
        rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact h _
      rw [show f a - (-1)^k * -1 * f (a+k+1) =
        (f a - (-1)^k * f (a+k)) + (-1)^k * (f (a+k) + f (a+k+1)) by ring]
      exact (abs_add_le _ _).trans (add_le_add ih he)
  have hh := hpath m
  rw [tour,Fin.natCast_self,add_zero,hm.neg_one_pow,neg_one_mul,sub_neg_eq_add,
    ← two_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
  exact hh

end PhasePrices.Merge
