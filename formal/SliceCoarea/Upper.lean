import SliceCoarea.Small
import SliceCoarea.Maximal
import Mathlib.Tactic.Linarith

/-! Approximate upper tests on a cylinder tree. The same error is charged
to a small set and to its parent. The maximal estimate removes it on almost
every path before taking the Hausdorff bound. -/

noncomputable section

namespace SliceCoarea

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {d : ℝ} {K : ℝ≥0∞}

/-- The real variable b permits a cover of diameter cost arbitrarily close
to the tested set, including sets of diameter zero. Cells are listed by
nondecreasing generation. Charges are paid just once over all generations. -/
structure UpperTests (μ : Measure X) (d : ℝ) (K : ℝ≥0∞) where
  cells : ℕ → Set X
  ordered : OrderedCells cells
  z : ℕ → X
  e : ℕ → ℝ≥0∞
  sum_ne_top : ∑' i, e i ≠ ∞
  q : ℝ
  L : ℝ
  hL : 0 < L
  hq : q < K.toReal
  test : ∀ᵐ x ∂μ, ∀ n : ℕ, ∃ r : ℝ≥0∞, 0 < r ∧ r ≠ ∞ ∧
    ∀ A : Set X, x ∈ A → ediam A ≤ r →
      ∀ b : ℝ, (ediam A ^ d).toReal < b →
        ∃ i ≥ n, x ∈ cells i ∧
          μ.real A ≤ q * b + (cost cells z e i).toReal ∧
          μ.real (cells i) ≤ L * b + (cost cells z e i).toReal

theorem absorb {m p a q L b t : ℝ} (hL : 0 < L) (hq : q < t)
    (hm : m ≤ q * b + a) (hp : p ≤ L * b + a)
    (ha : a ≤ (t - q) / (L + (t - q)) * p) :
    m ≤ t * b := by
  have ht : 0 < t - q := sub_pos.mpr hq
  rw [div_mul_eq_mul_div, le_div_iff₀ (add_pos hL ht)] at ha
  have hb : a ≤ (t - q) * b := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [ha, mul_le_mul_of_nonneg_left hp ht.le]
  linarith only [hm, hb]

theorem UpperTests.ae_small [IsFiniteMeasure μ] (T : UpperTests μ d K)
    (hd : 0 < d) (hK : 0 < K) (hk : K ≠ ∞) :
    ∀ᵐ x ∂μ, ∃ r > 0, SmallAt μ d K r x := by
  let a := (K.toReal - T.q) / (T.L + (K.toReal - T.q))
  have hgap := sub_pos.mpr T.hq
  have ha : 0 < a := div_pos hgap (add_pos T.hL hgap)
  have hsmall := ae_cost_le (μ := μ) T.ordered T.sum_ne_top T.z
    (ENNReal.ofReal_pos.mpr ha)
  filter_upwards [T.test, hsmall] with x hx hcost
  obtain ⟨n, hn⟩ := eventually_atTop.mp hcost
  obtain ⟨r, hr, hrfin, htest⟩ := hx n
  refine ⟨r, hr, ?_⟩
  intro A hA hdiam
  have hfin := ENNReal.rpow_ne_top_of_nonneg hd.le
    (ne_top_of_le_ne_top hrfin hdiam)
  rw [← ENNReal.toReal_le_toReal (measure_ne_top μ A) (ENNReal.mul_ne_top hk hfin),
    ENNReal.toReal_mul, ← div_le_iff₀' (ENNReal.toReal_pos hK.ne' hk)]
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro b hb
  obtain ⟨i, hi, hxi, hm, hp⟩ := htest A hA hdiam b hb
  rw [div_le_iff₀' (ENNReal.toReal_pos hK.ne' hk)]
  have hc := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ (T.cells i)))
    (hn i hi hxi)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at hc
  exact absorb T.hL T.hq hm hp hc

end SliceCoarea
