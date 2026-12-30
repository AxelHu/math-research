module
public import PriceImaginary.Five
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The F₅ histogram

After parametrization the hit test only reads the two coordinates
(a+2c,b) of the translation. The finite arithmetic therefore involves
625 cases. The small numerical checks use kernel reduction.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Five

open Finset

def marked (x y : F) : ℤ := if x = 0 ∧ y = 0 then 1 else 0

/-- Membership in the line of multiples of T²-2. -/
def hit (p : Row) : ℤ := marked (p.1 + 2 * p.2.2) p.2.1

def score (x : Table) : ℤ := (∑ i, hit (x.1 i)) - ∑ i, hit (x.2 i)

/-- Four free coordinates after quotienting by the common marked line. -/
def reduced (u v a b : F) : ℤ :=
  marked (a + 2*u + 4*v) (b + 4*u + 3*v) + marked a (b + 4*(u+v)) +
  marked (a+u+v) (b+3*v) -
  (marked a (b+2*u) + marked (a+3*u) (b+u) + marked a b)

theorem score_table (u v a b c : F) :
    score (table (u, v, a, b, c)) = reduced u v (a + 2*c) b := by
  simp only [score, Fin.sum_univ_three]
  simp [table, hit, reduced]
  congr 3 <;> first | grind | (congr 1 <;> grind)

set_option maxHeartbeats 3000000 in
/-- The only possible imbalances. -/
theorem support : ∀ u v a b : F,
    reduced u v a b = -3 ∨ reduced u v a b = -1 ∨
    reduced u v a b = 0 ∨ reduced u v a b = 1 := by
  decide +kernel

def count (d : ℤ) : ℕ :=
  ∑ u : F, ∑ v : F, ∑ a : F, ∑ b : F, if reduced u v a b = d then 1 else 0

set_option maxHeartbeats 3000000 in
theorem counts :
    count (-3) = 4 ∧ count (-1) = 36 ∧ count 0 = 537 ∧ count 1 = 48 := by
  decide +kernel

/-- Choose the finite enumeration by our explicit parametrization. -/
noncomputable instance matchedFintype : Fintype {x : Table // Matched x} :=
  Fintype.ofEquiv Parameters solutions

theorem card_matched : Fintype.card {x : Table // Matched x} = 3125 := by
  rw [← Fintype.card_congr solutions]
  simp [Parameters, Row, F, ZMod.card]

variable {R : Type*} [CommSemiring R]

private theorem sum_reduced (f : ℤ → R) :
    ∑ u : F, ∑ v : F, ∑ a : F, ∑ b : F, f (reduced u v a b) =
      4 * f (-3) + 36 * f (-1) + 537 * f 0 + 48 * f 1 := by
  let E (t d : ℤ) : ℕ := if t = d then 1 else 0
  have h (u v a b : F) : f (reduced u v a b) =
      (E (reduced u v a b) (-3) : R) * f (-3) + (E (reduced u v a b) (-1) : R) * f (-1)
      + (E (reduced u v a b) 0 : R) * f 0 + (E (reduced u v a b) 1 : R) * f 1 := by
    rcases support u v a b with ht | ht | ht | ht <;> rw [ht] <;> norm_num [E]
  simp_rw [h, sum_add_distrib, ← sum_mul, ← Nat.cast_sum]
  change (count (-3) : R) * f (-3) + (count (-1) : R) * f (-1) +
    (count 0 : R) * f 0 + (count 1 : R) * f 1 = _
  obtain ⟨h₁, h₂, h₃, h₄⟩ := counts
  rw [h₁, h₂, h₃, h₄]
  norm_num

/-- The complete distribution, as an identity against any test function. -/
theorem histogram (f : ℤ → R) :
    ∑ x : {x : Table // Matched x}, f (score x.val) =
      20 * f (-3) + 180 * f (-1) + 2685 * f 0 + 240 * f 1 := by
  rw [← Equiv.sum_comp solutions]
  change ∑ p : Parameters, f (score (table p)) = _
  simp_rw [Fintype.sum_prod_type, score_table]
  have h (u v : F) :
      ∑ a : F, ∑ b : F, ∑ c : F, f (reduced u v (a + 2*c) b) =
        5 * ∑ a : F, ∑ b : F, f (reduced u v a b) := by
    simp_rw [show ∀ a : F, (∑ b : F, ∑ c : F, f (reduced u v (a + 2*c) b)) =
      ∑ c : F, ∑ b : F, f (reduced u v (a + 2*c) b) from fun _ => sum_comm]
    rw [sum_comm]
    have he (c : F) :
        ∑ a : F, ∑ b : F, f (reduced u v (a + 2*c) b) =
          ∑ a : F, ∑ b : F, f (reduced u v a b) :=
      Equiv.sum_comp (Equiv.addRight (2*c)) (fun a => ∑ b : F, f (reduced u v a b))
    simp_rw [he, sum_const, card_univ, nsmul_eq_mul]
    simp [F, ZMod.card]
  simp_rw [h, ← mul_sum, sum_reduced]
  ring

end PhasePrices.Imaginary.Five
