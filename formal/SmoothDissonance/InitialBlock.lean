import SmoothDissonance.EntropySlope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A direct choice of exponent on a large initial block. Only the
exceptional probability, with no rate of decay, has to tend to zero.
The size of the partition is allowed to vary from block to block. -/

open Finset Filter Topology
namespace SmoothDissonance.InitialBlock

variable {I : Type*} [Fintype I]

theorem good_bad (m : I → ℝ) (bad : Finset I) {u t ε : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hone : ∑ i, m i = 1) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hbad : ∑ i ∈ bad, m i ≤ ε) (hgood : ∀ i, i ∉ bad → m i ≤ t) :
    EntropySlope.powerSum m (1+u) ≤ t^u + ε := by
  classical
  have hi (i : I) : m i ≤ 1 :=
    (single_le_sum (fun j _ => hm j) (mem_univ i)).trans_eq hone
  calc
    _ ≤ ∑ i, (m i * t^u + if i ∈ bad then m i else 0) := by
      unfold EntropySlope.powerSum
      apply sum_le_sum
      intro i _
      rw [Real.rpow_add_of_nonneg (hm i) zero_le_one hu, Real.rpow_one]
      by_cases hb : i ∈ bad
      · rw [if_pos hb]
        exact (mul_le_of_le_one_right (hm i) (Real.rpow_le_one (hm i) (hi i) hu)).trans
          (le_add_of_nonneg_left (mul_nonneg (hm i) (Real.rpow_nonneg ht _)))
      · rw [if_neg hb, add_zero]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm i) (hgood i hb) hu) (hm i)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, hone, one_mul]
      simpa using add_le_add_right hbad (t^u)

/-- We couple the small power increment and the first block length.
The parameter A may be arbitrarily large, independently of M. -/
theorem scaled_exponent (m : I → ℝ) (bad : Finset I) {M : ℕ} {ε b A : ℝ}
    (hM : 0 < M) (hA : 0 ≤ A) (hm : ∀ i, 0 ≤ m i) (hone : ∑ i, m i = 1)
    (hbad : ∑ i ∈ bad, m i ≤ ε)
    (hgood : ∀ i, i ∉ bad → m i ≤ Real.exp (-b * M)) :
    EntropySlope.powerSum m (1 + A/(M:ℝ)) ≤ Real.exp (-b*A) + ε := by
  have h := good_bad m bad hm hone (by positivity : 0 ≤ A/(M:ℝ))
    (Real.exp_pos _).le hbad hgood
  have hM' : (M:ℝ) ≠ 0 := by positivity
  rwa [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    show -b * (M:ℝ) * (A/M) = -b*A by field_simp] at h

/-- This works even with a fixed cost C outside the small power.
The choice is simultaneous over all finite alphabets and distributions. -/
theorem uniform_choice {a b C : ℝ} {ε : ℕ → ℝ}
    (hab : a < b) (hC : 1 ≤ C) (he : Tendsto ε atTop (𝓝 0)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ M : ℕ in atTop, 0 < M ∧ 1 + A/M ≤ 2 ∧
      ∀ (J : Type) [Fintype J] (m : J → ℝ) (bad : Finset J),
        (∀ i, 0 ≤ m i) → (∑ i, m i = 1) →
        (∑ i ∈ bad, m i ≤ ε M) → (∀ i, i ∉ bad → m i ≤ Real.exp (-b * M)) →
        C * EntropySlope.powerSum m (1 + A/(M:ℝ)) ≤ Real.exp (-a*A) := by
  have hpos : 0 < C := zero_lt_one.trans_le hC
  let A := (Real.log C + 1) / (b-a)
  have hA : 0 < A := div_pos (by linarith [Real.log_nonneg hC]) (sub_pos.mpr hab)
  have hgap : Real.log C + 1 = (b-a)*A := (mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')).symm
  have hstrict : C * Real.exp (-b*A) < Real.exp (-a*A) := by
    calc
      _ = Real.exp (Real.log C + -b*A) := by rw [Real.exp_add, Real.exp_log hpos]
      _ < _ := Real.exp_lt_exp.mpr (by linarith)
  have hlim : Tendsto (fun M : ℕ => C * (Real.exp (-b*A) + ε M))
      atTop (𝓝 (C * Real.exp (-b*A))) := by
    simpa using (he.const_add (Real.exp (-b*A))).const_mul C
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A),
    hlim.eventually_lt_const hstrict] with M hM hbig h
  have hsmall : A / (M:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hbig
  refine ⟨hM, by linarith, ?_⟩
  intro J inst m bad hm hone hbad hgood
  exact (mul_le_mul_of_nonneg_left
    (scaled_exponent m bad hM hA.le hm hone hbad hgood) hpos.le).trans h.le

/-- Iterate a fixed block with a bounded final remainder. The harmless
multiplicative constant is exp a, independent of the number of blocks. -/
theorem iterate (S : ℕ → ℝ) {M : ℕ} {a D : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (h0 : ∀ n, 0 ≤ S n) (h1 : ∀ n, S n ≤ 1)
    (hcut : ∀ n, S (n + M) ≤ D * S M * S n) (hblock : D * S M ≤ Real.exp (-a)) :
    ∀ n, S n ≤ Real.exp (a - a * n / M) := by
  have hM' : 0 < (M : ℝ) := by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : M ≤ n
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      have hl : l < M + l := by omega
      rw [Nat.add_comm]
      calc
        _ ≤ D * S M * S l := hcut l
        _ ≤ Real.exp (-a) * Real.exp (a - a * l / M) :=
          mul_le_mul hblock (ih l hl) (h0 l) (Real.exp_pos _).le
        _ = _ := by
          rw [← Real.exp_add]
          push_cast
          congr 1
          field_simp
          ring
    · apply (h1 n).trans
      apply Real.one_le_exp_iff.mpr
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hM').mpr
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hn)) ha

end SmoothDissonance.InitialBlock
