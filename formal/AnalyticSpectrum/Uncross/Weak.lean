import AnalyticSpectrum.Uncross.Pair
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Basic

/-! Weak lower semicontinuity of integrals, proved using Lipschitz minorants.
The functions need not be continuous, and no common bound over a family of
objectives is used. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Filter Topology

variable {X : Type*} [MetricSpace X] {f : X → ℝ} {b : ℝ}

def minorant (f : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  sInf (Set.range (fun y => f y + (n : ℝ) * dist x y))

private theorem minorant_le_cost (hb : ∀ x, b ≤ f x) (n : ℕ) (x y : X) :
    minorant f n x ≤ f y + (n : ℝ) * dist x y := by
  refine csInf_le ⟨b, ?_⟩ ⟨y, rfl⟩
  rintro _ ⟨z, rfl⟩
  exact (hb z).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) dist_nonneg))

theorem minorant_le (hb : ∀ x, b ≤ f x) (n : ℕ) (x : X) : minorant f n x ≤ f x := by
  simpa using minorant_le_cost hb n x x

theorem le_minorant (hb : ∀ x, b ≤ f x) (n : ℕ) (x : X) : b ≤ minorant f n x := by
  refine le_csInf ⟨_, x, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  exact (hb y).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) dist_nonneg))

private theorem minorant_sub_le (hb : ∀ x, b ≤ f x) (n : ℕ) (x y : X) :
    minorant f n x - (n : ℝ) * dist x y ≤ minorant f n y := by
  refine le_csInf ⟨_, y, rfl⟩ ?_
  rintro _ ⟨z, rfl⟩
  have h := mul_le_mul_of_nonneg_left (dist_triangle x y z) (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_add] at h
  linarith [minorant_le_cost hb n x z]

theorem continuous_minorant (hb : ∀ x, b ≤ f x) (n : ℕ) : Continuous (minorant f n) := by
  suffices LipschitzWith (n : NNReal) (minorant f n) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_le]
  have h := minorant_sub_le hb n y x
  rw [dist_comm y x] at h
  simp only [NNReal.coe_natCast]
  constructor <;> linarith [minorant_sub_le hb n x y]

theorem tendsto_minorant (hb : ∀ x, b ≤ f x) (hf : LowerSemicontinuous f) (x : X) :
    Tendsto (fun n => minorant f n x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne : f x - ε / 2 < f x := by linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hf x (f x - ε / 2) hne)
  obtain ⟨N, hN⟩ := exists_nat_gt ((f x - b) / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlow : f x - ε / 2 ≤ minorant f n x := by
    refine le_csInf ⟨_, x, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    by_cases h : dist x y < δ
    · have h' : f x - ε / 2 < f y := hball (Metric.mem_ball.mpr ((dist_comm y x).trans_lt h))
      exact h'.le.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) dist_nonneg))
    · have h' : (f x - b) / δ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      have hnδ := (div_lt_iff₀ hδ).mp h'
      have hdist := mul_le_mul_of_nonneg_left (not_lt.mp h) (Nat.cast_nonneg (α := ℝ) n)
      linarith [hb y]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [minorant_le hb n x]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]

theorem weak_lsc (hb : ∀ x, b ≤ f x) (hf : LowerSemicontinuous f) (hi : Test f) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) := by
  intro μ a ha
  have hc (n : ℕ) := continuous_minorant hb n
  have ht : Tendsto (fun n => ∫ x, minorant f n x ∂(μ : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ + ‖b‖)
    · exact fun n => (hc n).aestronglyMeasurable
    · exact (hi (μ : Measure X)).norm.add (integrable_const _)
    · intro n
      refine Eventually.of_forall fun x => ?_
      simp only [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [minorant_le hb n x, le_minorant hb n x,
        neg_le_abs b, le_abs_self (f x), abs_nonneg (f x), abs_nonneg b]
    · exact Eventually.of_forall (tendsto_minorant hb hf)
  obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds ha)).exists
  let g : C(X, ℝ) := ⟨minorant f n, hc n⟩
  have hg := ProbabilityMeasure.continuous_integral_continuousMap g
  filter_upwards [hg.continuousAt.eventually (Ioi_mem_nhds hn)] with ν hν
  refine lt_of_lt_of_le hν (integral_mono ?_ (hi (ν : Measure X)) (minorant_le hb n))
  exact (hc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end AnalyticSpectrum.Uncross
