module
public import PriceImaginary.Moment
public import PriceImaginary.Count
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First observation at order three over F₅

All permutations of all smaller orders are covered by interpolation.
The displayed triple matching separates every positive grouped power
by the exact histogram and the rational Gaussian sector argument.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Five

open Polynomial Complex Finset
open scoped ComplexConjugate

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def point (t : Fin 5) : F := t

/-- All five evaluation letters. -/
def read (t : Fin 5) (v : Row) := value v t

noncomputable def poly (p : Row) : F[X] :=
  C p.1 + C p.2.1 * X + C p.2.2 * X ^ 2

theorem eval_poly (t : F) (p : Row) : (poly p).eval t = value p t := by
  simp [poly, value]

theorem poly_injective : Function.Injective poly := by
  intro p q he
  have h (t : F) : value p t = value q t := by rw [← eval_poly, ← eval_poly, he]
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  unfold value at h₀ h₁ h₂
  ext <;> grind

theorem poly_degree (p : Row) : (poly p).natDegree ≤ 2 := by
  unfold poly
  apply (natDegree_add_le ..).trans
  apply max_le
  · apply (natDegree_add_le ..).trans
    refine max_le (by simp) ((natDegree_C_mul_le p.2.1 X).trans ?_)
    rw [natDegree_X]
    exact Nat.le_succ 1
  · exact (natDegree_C_mul_le p.2.2 (X ^ 2)).trans_eq (natDegree_X_pow 2)

/-- The designated test, used on both copies of each readout. -/
noncomputable def test (t : Fin 5) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (matching t) (bijective t)

def identify : {x : Table // Matched x} ≃ {x // Compatible read test test x} where
  toFun x := ⟨x.val, fun t i => ⟨x.property t i, x.property t i⟩⟩
  invFun x := ⟨x.val, fun t i => (x.property t i).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact complex moment, with the common state normalization suppressed. -/
theorem test_value : moment read test test hit I = 2685 + 80 * I := by
  classical
  have h : moment read test test hit I =
      ∑ x : {x : Table // Matched x}, I ^ score x.val := by
    exact moment_equiv read test test hit I identify
  rw [h, histogram (fun d => I ^ d)]
  have he : I ^ (-3 : ℤ) = I := by
    rw [zpow_neg, show I ^ (3 : ℤ) = -I from I_pow_three, inv_neg, inv_I, neg_neg]
  rw [he, zpow_neg_one, inv_I, zpow_zero, zpow_one]
  ring

theorem test_all_powers {n : ℕ} (hn : 0 < n) :
    moment read test test hit I ^ n ≠ moment read test test hit (-I) ^ n := by
  rw [← conj_I, moment_conj, test_value]
  exact powers_ne (a := 2685) (b := 80) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hn

/-- First separation, including both permutations per letter. -/
theorem first_three {n : ℕ} (hn : 0 < n) :
    (∀ h : ℕ, h < 3 → ∀ π τ : Fin 5 → Equiv.Perm (Fin h),
      moment read π τ hit I ^ n = moment read π τ hit (-I) ^ n) ∧
    moment read test test hit I ^ n ≠ moment read test test hit (-I) ^ n := by
  refine ⟨?_, test_all_powers hn⟩
  intro h hh π τ
  have hc : Fintype.card (Fin h) * 2 < Fintype.card (Fin 5) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    omega
  have hj : ∀ (t : Fin 5) (v : Row), read t v = (poly v).eval (point t) :=
    fun t v => (eval_poly (point t) v).symm
  have he := moment_low (K := F) (V := Row) (J := Fin 5) (e := 2) (H := Fin h)
    (x := point) (hx := fun _ _ he => he)
    (P := poly) (hP := poly_injective) (hd := poly_degree)
    (L := read) (hL := hj) hc π τ hit I (-I)
  exact congrArg (fun z : ℂ => z ^ n) he

end PhasePrices.Imaginary.Five
