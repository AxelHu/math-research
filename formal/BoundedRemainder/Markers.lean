import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The three neighbouring labels used in propagation and the parallel
rays on a linear piece of the denominator envelope in Preprint 236.
-/

namespace BoundedRemainder

open Finset

/-- The factorization is A = U*g. U and g are coprime and g divides V.
The two congruences need only come from the three consecutive candidates. -/
theorem central_label {U V g left middle right : ℤ}
    (hu : IsCoprime U V) (hg : IsCoprime U g) (hv : g ∣ V)
    (hl : U*g ∣ V*middle - U*left) (hr : U*g ∣ V*right - U*middle) :
    U*g ∣ middle := by
  have h₁ : U ∣ V*middle := by
    have h := dvd_add ((dvd_mul_right U g).trans hl) (dvd_mul_right U left)
    simpa using h
  have h₂ : g ∣ U*middle := by
    have h := dvd_sub (hv.mul_right right) ((dvd_mul_left g U).trans hr)
    simpa using h
  exact hg.mul_dvd (hu.dvd_of_dvd_mul_left h₁) (hg.symm.dvd_of_dvd_mul_left h₂)

def denExp (a b c s j : ℕ) : ℕ := a*j - (b*s+c)

/-- An envelope floor k is characterized by the two inequalities.
At distance d > 0, every exponent is bounded and at least one is positive. -/
theorem ray_exponents {ι : Type*} (I : Finset ι) (a b c : ι → ℕ)
    {s k d : ℕ} (hd : 0 < d)
    (hf : ∀ i ∈ I, a i*k ≤ b i*s + c i)
    (ht : ∃ i ∈ I, b i*s + c i < a i*(k+1)) :
    (∀ i ∈ I, denExp (a i) (b i) (c i) s (k+d) ≤ a i*d) ∧
    ∃ i ∈ I, 0 < denExp (a i) (b i) (c i) s (k+d) := by
  constructor
  · intro i hi
    unfold denExp
    rw [mul_add]
    have := hf i hi
    omega
  · obtain ⟨i, hi, h⟩ := ht
    refine ⟨i, hi, Nat.sub_pos_of_lt (lt_of_lt_of_le h ?_)⟩
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hd k)

theorem ray_denominator {ι : Type*} (I : Finset ι) (a b c prime : ι → ℕ)
    {s k d : ℕ} (hd : 0 < d) (hp : ∀ i ∈ I, 1 < prime i)
    (hf : ∀ i ∈ I, a i*k ≤ b i*s + c i)
    (ht : ∃ i ∈ I, b i*s + c i < a i*(k+1)) :
    let M := ∏ i ∈ I, prime i ^ denExp (a i) (b i) (c i) s (k+d)
    1 < M ∧ M ∣ (∏ i ∈ I, prime i ^ a i)^d := by
  obtain ⟨hup, i, hi, hpos⟩ := ray_exponents I a b c hd hf ht
  dsimp
  constructor
  · apply lt_of_lt_of_le (one_lt_pow₀ (hp i hi) hpos.ne')
    apply Nat.le_of_dvd _ (dvd_prod_of_mem _ hi)
    apply Nat.pos_of_ne_zero
    exact prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (lt_trans Nat.zero_lt_one (hp j hj)).ne'
  · rw [← prod_pow]
    apply prod_dvd_prod_of_dvd
    intro j hj
    rw [← pow_mul]
    exact pow_dvd_pow _ (hup j hj)

/-- Consecutive samples in a run of small representatives grow in one
of the two directions. The input multiplier and lower denominator bound
are separated from the choice of which direction to use. -/
theorem short_run (x : ℕ → ℝ) {r M : ℝ} {n : ℕ} (hr : 0 < r) (hM : 0 < M)
    (h₀ : 1 ≤ M * |x 0|) (hn : |x n| ≤ 1)
    (step : ∀ j < n, x (j+1) = r * x j) :
    r^n ≤ M := by
  have he : ∀ j ≤ n, x j = r^j * x 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [step j hj, ih (by omega), pow_succ]
      ring
  rw [he n le_rfl, abs_mul, abs_of_pos (pow_pos hr _)] at hn
  calc
    r^n = r^n * 1 := (mul_one _).symm
    _ ≤ r^n * (M * |x 0|) := mul_le_mul_of_nonneg_left h₀ (pow_pos hr _).le
    _ = M * (r^n * |x 0|) := by ring
    _ ≤ M := mul_le_of_le_one_right hM.le hn

end BoundedRemainder
