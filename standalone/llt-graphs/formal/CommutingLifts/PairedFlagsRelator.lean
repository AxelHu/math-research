module
public import CommutingLifts.PairedFlagsColumns
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The matching equation on a factorial alternant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PairedFlags

open Finset
open scoped Classical

namespace Newton

open PowerSeries

variable {R ι : Type*} [CommRing R]

/-- Newton columns evaluated at the labelled points of A. -/
def columns (d : ℕ) (u : ℕ → R) (A : ι → ℕ) (j : ℕ) (i : ι) : R :=
  ∏ h ∈ Ioc j d, (u (A i) - u h)

theorem stop (d : ℕ) (u : ℕ → R) (A : ι → ℕ)
    (j : ℕ) (i : ι) (hj : j < A i) (hi : A i ≤ d) :
    columns d u A j i = 0 := by
  apply prod_eq_zero (mem_Ioc.mpr ⟨hj, hi⟩)
  exact sub_self _

theorem column_chain (d : ℕ) (u : ℕ → R) (A : ι → ℕ)
    (hA : ∀ i, 0 < A i ∧ A i ≤ d) :
    Chain d (u ∘ A) u (columns d u A) where
  nil i := stop _ _ _ _ _ (hA i).1 (hA i).2
  step b hb i := by
    unfold columns
    rw [← insert_Ioc_add_one_left_eq_Ioc hb,
      prod_insert (show b+1 ∉ Ioc (b+1) d by simp)]
    rfl

variable [DecidableEq ι] [Fintype ι]

def below (A : ι → ℕ) (b : ℕ) : Finset ι := univ.filter (fun i => A i ≤ b)

/-- This is the coefficient of the quotient of the two row products. -/
def relation (u : ℕ → R) (A L : ι → ℕ) (b m : ℕ) : R :=
  coeff m ((∏ i ∈ below A b, lin (u (A i))) *
    ∏ j ∈ below L b, geo (u (L j)))

/-- In the quotient killing strictly earlier determinants, the excess
coefficient kills the current determinant. No division by a root
difference is used in this statement. -/
theorem annihilator (d : ℕ) (u : ℕ → R) (A L : ι → ℕ)
    (hA : ∀ i, 0 < A i ∧ A i ≤ d) (hL : ∀ j, L j ≤ d)
    (hlow : ∀ H < L, (table (columns d u A) H).det = 0)
    (b m : ℕ) (hm : (below A b).card - (below L b).card < m) :
    relation u A L b m * (table (columns d u A) L).det = 0 := by
  have h : ∀ j ∈ below L b, ∀ i ∉ below A b,
      (table (columns d u A) L) i j = 0 := by
    intro j hj i hi
    simp only [below, mem_filter, mem_univ, true_and] at hj hi
    exact stop d u A _ i (by omega) (hA i).2
  have hv := bound (u ∘ A) _ _ _ h m hm
  rw [triangular (column_chain d u A hA) _ _ hL hlow, ← mul_assoc, coeff_mul_C] at hv
  exact hv

end Newton

end PairedFlags

end
end CommutingLifts
