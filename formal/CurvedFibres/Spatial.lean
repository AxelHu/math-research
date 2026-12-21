import CurvedFibres.Quantitative
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From a single-scale heavy-ball estimate to simultaneous truncation

Here S is a natural logarithmic rate per dyadic level. The dimension of
the source in the usual units is S / log 2.
-/

open MeasureTheory Metric Set Real
open scoped ENNReal

namespace CurvedFibres

/-- A linear factor is harmless at the cost of halving the decay rate. -/
theorem absorb_linear {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((n : ℝ) + 1) * exp (-a * n) ≤ (2 / a + 1) * exp (-(a / 2) * n) := by
  have hh : 0 ≤ a / 2 * n := by positivity
  have hs := Real.add_one_le_exp (a / 2 * n)
  have hh' : (n : ℝ) ≤ 2 / a * exp (a / 2 * n) := by
    calc
      _ = 2 / a * (a / 2 * (n : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hm : (n : ℝ) + 1 ≤ (2 / a + 1) * exp (a / 2 * n) := by
    rw [add_mul, one_mul]
    exact add_le_add hh' (by linarith)
  refine (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem absorb_two {a b C K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (n : ℕ) :
    ((n : ℝ) + 1) * (C * exp (-a * n)) + ((n : ℝ) + 1) * (K / exp (b * n)) ≤
      ((C + K) * (2 / min a b + 1)) * exp (-(min a b / 2) * n) := by
  have hm : 0 < min a b := lt_min ha hb
  have hle (x : ℝ) (hx : min a b ≤ x) :
      exp (-x * n) ≤ exp (-(min a b) * n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx) (Nat.cast_nonneg n))
  rw [div_eq_mul_inv, ← exp_neg, ← neg_mul b]
  calc
    _ ≤ ((n : ℝ) + 1) * (C * exp (-(min a b) * n)) +
        ((n : ℝ) + 1) * (K * exp (-(min a b) * n)) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle a (min_le_left _ _)) hC)
          (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle b (min_le_right _ _)) hK)
          (by positivity))
    _ = (C + K) * (((n : ℝ) + 1) * exp (-(min a b) * n)) := by ring
    _ ≤ _ := by
      rw [mul_assoc (C + K) (2 / min a b + 1)]
      exact mul_le_mul_of_nonneg_left (absorb_linear hm n) (add_nonneg hC hK)

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]

/-- The heavy-ball estimate at one scale, allowing any fixed enlargement. -/
def Spatial (μ : Measure Y) (S : ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u : ℕ,
    μ {x | ENNReal.ofReal (exp ((ε - S) * u)) < μ (closedBall x (R * mesh u))} ≤
      ENNReal.ofReal (C * exp (-c * u))

/-- All levels up to n, with the same permitted multiplicative loss.
Very coarse levels have an empty exceptional set. -/
theorem Spatial.simultaneous {μ : Measure Y} [IsProbabilityMeasure μ]
    {S : ℝ} (hS : 0 < S) (h : Spatial μ S) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      μ {x | ∃ u ≤ n, ENNReal.ofReal (exp (ε * n) * exp (-S) ^ u) <
        μ (closedBall x (R * mesh u))} ≤
        (n + 1 : ℕ) * ENNReal.ofReal (C * exp (-c * n)) := by
  obtain ⟨C, c, hC, hc, hu⟩ := h R ε hε
  refine ⟨C, c * (ε / S), hC, by positivity, ?_⟩
  intro n
  let E (u : ℕ) := {x | ENNReal.ofReal (exp (ε * n) * exp (-S) ^ u) <
    μ (closedBall x (R * mesh u))}
  have hlevel (u : ℕ) (hun : u ≤ n) :
      μ (E u) ≤ ENNReal.ofReal (C * exp (-(c * (ε / S)) * n)) := by
    by_cases hcoarse : S * u ≤ ε * n
    · have hempty : E u = ∅ := by
        refine Set.eq_empty_of_forall_notMem ?_
        intro x hx
        have hlarge : 1 ≤ exp (ε * n) * exp (-S) ^ u := by
          rw [← exp_nat_mul, ← exp_add, one_le_exp_iff]
          linarith
        have hle := (measure_mono (μ := μ) (Set.subset_univ (closedBall x (R * mesh u))))
        rw [measure_univ] at hle
        exact not_lt.mpr (hle.trans (ENNReal.ofReal_one.symm.le.trans
          (ENNReal.ofReal_le_ofReal hlarge))) hx
      rw [hempty, measure_empty]
      exact zero_le _
    · have hh : (ε / S) * (n : ℝ) ≤ u := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hS]
        linarith
      have hab : exp ((ε - S) * u) ≤ exp (ε * n) * exp (-S) ^ u := by
        rw [← exp_nat_mul, ← exp_add, exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hun : (u : ℝ) ≤ n) hε.le]
      have hscale := ENNReal.ofReal_le_ofReal hab
      refine (measure_mono ?_).trans ((hu u).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)))
      · intro x hx
        exact hscale.trans_lt hx
      · linarith [mul_le_mul_of_nonneg_left hh hc.le]
  have hsub : {x | ∃ u ≤ n, x ∈ E u} ⊆ ⋃ u ∈ Finset.range (n + 1), E u := by
    rintro x ⟨u, hu, hx⟩
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_range.mpr (Nat.lt_succ_of_le hu), hx⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun u hu' =>
    hlevel u (Nat.le_of_lt_succ (Finset.mem_range.mp hu'))).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]

end CurvedFibres
