module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Recovering one missing column of a cyclic evaluation table

For three frequency intervals of length d+1 starting at 0, v and v+m
modulo 2m, a missing frequency is explicit once d+1 < m. We work with
the corresponding weight exponent q, i.e. minus that frequency.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Polynomial Finset

theorem missing_weight {m d : ℕ} (hd : d + 1 < m) (v : ℕ) :
    ∃ q : ℕ, (∀ i ≤ d, ¬ 2 * m ∣ q + i) ∧
      (∀ i ≤ d, ¬ 2 * m ∣ q + v + i) ∧
      (∀ i ≤ d, ¬ 2 * m ∣ q + v + m + i) := by
  let q := m - (v + d + 1) % m
  have ht := Nat.mod_lt (v + d + 1) (by omega : 0 < m)
  have hq : 0 < q ∧ q ≤ m := by unfold q; omega
  have hdiv : m ∣ q + v + d + 1 := by
    refine ⟨(v + d + 1) / m + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    have he := Nat.mod_add_div (v + d + 1) m
    unfold q
    omega
  have hw : ∀ i ≤ d, ¬m ∣ q + v + i := by
    intro i hi hx
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub hdiv hx)
  refine ⟨q, fun i hi => Nat.not_dvd_of_pos_of_lt (by omega) (by omega), ?_, ?_⟩
  · exact fun i hi he => hw i hi (dvd_trans (Nat.dvd_mul_left m 2) he)
  · intro i hi he
    have hu := dvd_trans (Nat.dvd_mul_left m 2) he
    rw [show q + v + m + i = q + v + i + m by omega,
      Nat.dvd_add_left (dvd_refl _)] at hu
    exact hw i hi hu

variable {K G : Type*} [Field K] [Group G] [Fintype G]

/-- Cyclic orthogonality in the base field or an extension. -/
theorem sum_power_eq_zero (w : G →* K) (g : G) {a : ℕ}
    (ha : ¬ orderOf (w g) ∣ a) : ∑ u : G, w u ^ a = 0 := by
  have he : ∑ u : G, w u ^ a = w g ^ a * ∑ u : G, w u ^ a := by
    rw [mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro u
    change w g ^ a * w u ^ a = w (g * u) ^ a
    rw [map_mul, mul_pow]
  have hn : w g ^ a ≠ 1 := mt orderOf_dvd_iff_pow_eq_one.mpr ha
  exact (mul_eq_zero.mp (show (w g ^ a - 1) * (∑ u : G, w u ^ a) = 0 by
    rw [sub_mul, one_mul, ← he, sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem sum_polynomial_eq_zero (w : G →* K) (g : G) (p : K[X])
    {d a : ℕ} (hp : p.natDegree ≤ d) (ha : ∀ i ≤ d, ¬orderOf (w g) ∣ a + i) :
    ∑ u : G, w u ^ a * p.eval (w u) = 0 := by
  simp_rw [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  have he := sum_power_eq_zero w g (ha i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hp))
  simp_rw [show ∀ u, w u ^ a * (p.coeff i * w u ^ i) = p.coeff i * w u ^ (a + i)
    from fun u => by rw [pow_add]; ring]
  rw [← mul_sum, he, mul_zero]

/-- If a function with this spectrum vanishes off the identity, it vanishes
at the identity too. No restriction on the shift v is needed. -/
theorem recover_three_bands (w : G →* K) (g : G) {m d : ℕ}
    (hw : orderOf (w g) = 2 * m) (hd : d + 1 < m) (v : ℕ)
    (p b c : K[X]) (hp : p.natDegree ≤ d) (hb : b.natDegree ≤ d) (hc : c.natDegree ≤ d)
    (hm : ∀ u : G, u ≠ 1 →
      p.eval (w u) = w u ^ v * b.eval (w u) + w u ^ (v + m) * c.eval (w u)) :
    p.eval 1 = b.eval 1 + c.eval 1 := by
  obtain ⟨q, hq, hv, ht⟩ := missing_weight hd v
  have h₀ := sum_polynomial_eq_zero w g p hp (a := q) (by rw [hw]; exact hq)
  have h₁ := sum_polynomial_eq_zero w g b hb (a := q + v) (by rw [hw]; exact hv)
  have h₂ := sum_polynomial_eq_zero w g c hc (a := q + v + m) (by rw [hw]; exact ht)
  let F (u : G) := w u ^ q * p.eval (w u) -
    (w u ^ (q + v) * b.eval (w u) + w u ^ (q + v + m) * c.eval (w u))
  have hz : ∑ u, F u = 0 := by
    unfold F
    rw [sum_sub_distrib, sum_add_distrib, h₀, h₁, h₂]
    simp
  have hrest : ∀ u : G, u ≠ 1 → F u = 0 := by
    intro u hu
    unfold F
    rw [hm u hu, pow_add, pow_add, pow_add]
    ring
  rw [Fintype.sum_eq_single 1 hrest] at hz
  simpa [F, sub_eq_zero] using hz

/-- The sole exception among the stated affine parameters is (k,s)=(3,1). -/
theorem band_width {k s : ℕ} (hk : 3 ≤ k) (hs : 0 < s) (hne : k ≠ 3 ∨ s ≠ 1) :
    2 * s + 1 < s * k := by
  by_cases h : k = 3
  · subst k
    omega
  · have := Nat.mul_le_mul_left s (by omega : 4 ≤ k)
    omega

end PhasePrices.Imaginary
