import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! An explicit estimate for a rapidly decaying kernel from a polynomial
bound on the masses of sets covering the sublevel sets of its gauge. -/
noncomputable section
namespace ProductFibres.Layers
open MeasureTheory Set
open scoped ENNReal

def dyadicCost (D M : ℝ) : ℝ := 2^D * (1-2^(D-M))⁻¹

theorem dyadicCost_pos {D M : ℝ} (hM : D < M) : 0 < dyadicCost D M := by
  have h : 0 < 1-(2:ℝ)^(D-M) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hM))
  unfold dyadicCost
  positivity

theorem dyadic_decay {E : Type*} [MeasurableSpace E] {ξ : Measure E}
    [IsFiniteMeasure ξ] (s : E → ℝ) (hs : ∀ x, 1 ≤ s x)
    (F : ℝ → Set E) (hF : ∀ L, MeasurableSet (F L))
    (hcover : ∀ x L, s x ≤ L → x ∈ F L)
    {D M C : ℝ} (hD : 0 ≤ D) (hM : D < M) (hC : 0 ≤ C)
    (hc : ∀ L : ℝ, 1 ≤ L → ξ.real (F L) ≤ C*L^D) :
    (∫⁻ x, ENNReal.ofReal ((s x)^(-M)) ∂ξ) ≤ ENNReal.ofReal (C*dyadicCost D M) := by
  let r := (2:ℝ)^(D-M)
  have hr : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hM)
  let L (n : ℕ) : ℝ := 2^(n+1)
  let a (n : ℕ) : ℝ := ((2:ℝ)^n)^(-M)
  let f (n : ℕ) : E → ℝ≥0∞ := (F (L n)).indicator (fun _ => ENNReal.ofReal (a n))
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hF _)
  have hsum (n : ℕ) : a n*(C*(L n)^D) = C*2^D*r^n := by
    unfold a L r
    rw [pow_succ,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul zero_lt_two.le,← Real.rpow_natCast_mul zero_lt_two.le,
      ← Real.rpow_mul_natCast zero_lt_two.le]
    rw [show (D-M)*(n:ℝ) = (n:ℝ)*(-M)+(n:ℝ)*D by ring,Real.rpow_add zero_lt_two]
    ring
  calc
    _ ≤ ∫⁻ x, ∑' n, f n x ∂ξ := by
      apply lintegral_mono
      intro x
      obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (hs x) (show (1:ℝ) < 2 by norm_num)
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [show f n x = ENNReal.ofReal (a n) from indicator_of_mem (hcover x _ hn'.le) _]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity)
        hn (neg_nonpos.mpr (hD.trans hM.le)))
    _ = ∑' n, ∫⁻ x, f n x ∂ξ := lintegral_tsum fun n => (hf n).aemeasurable
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (C*2^D*r^n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      have ha : 0 ≤ a n := Real.rpow_nonneg (by positivity) _
      have hL : 1 ≤ L n := one_le_pow₀ one_le_two
      unfold f
      rw [lintegral_indicator_const (hF _),← hsum,ENNReal.ofReal_mul ha]
      apply mul_le_mul_right
      have h := ENNReal.ofReal_le_ofReal (hc (L n) hL)
      rwa [ofReal_measureReal] at h
    _ = _ := by
      have h := summable_geometric_of_lt_one hr.le hr'
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (h.mul_left _),
        tsum_mul_left,tsum_geometric_of_lt_one hr.le hr']
      unfold dyadicCost r
      rw [mul_assoc]

end ProductFibres.Layers
