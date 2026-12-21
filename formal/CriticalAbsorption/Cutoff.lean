import CriticalAbsorption.Confinement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A hard logarithmic cutoff

Take H = log D in the paper. Only measurability, nonnegativity,
and the indicated moment are needed. Constants in the confinement
estimate are uniform in the time and starting position.
-/

namespace CriticalAbsorption

open Real MeasureTheory Filter Set

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def cutoff {H : Ω → ℝ} (hm : Measurable H) (T : ℝ) : Mark μ where
  value z := if H z ≤ T then 1 else 0
  measurable := Measurable.ite (measurableSet_le hm measurable_const)
    measurable_const measurable_const
  allowed z := by split <;> simp

theorem cutoff_cost {H : Ω → ℝ} (hm : Measurable H) (hn : ∀ z, 0 ≤ H z)
    {p : ℝ} (hp : 0 ≤ p) (hi : Integrable (fun z ↦ H z ^ p) μ)
    {W : ℝ} (hw : 0 < W) (α : ℝ) :
    (cutoff (μ := μ) hm (W^α)).cost ≤ (∫ z, H z ^ p ∂μ) / W^(α*p) := by
  rw [Mark.cost,← integral_div]
  apply integral_mono_of_nonneg _ (hi.div_const (W^(α*p)))
  · filter_upwards with z
    simp only [cutoff]
    split
    · rw [sub_self]
      exact div_nonneg (Real.rpow_nonneg (hn _) _) (by positivity)
    next h =>
      rw [sub_zero,le_div_iff₀ (by positivity : 0 < W^(α*p)),one_mul,
        Real.rpow_mul hw.le]
      exact Real.rpow_le_rpow (by positivity) (le_of_not_ge h) hp
  · exact Eventually.of_forall fun z ↦ sub_nonneg.mpr ((cutoff (μ := μ) hm (W^α)).allowed z).2

private theorem cutoff_small {V p : ℝ} (hv : 0 < V) (hp : 2 < p) (M : ℝ) :
    ∀ᶠ W in atTop, M / W^p ≤ (π/W)^2 * V / 1000000 := by
  have he := (tendsto_rpow_atTop (sub_pos.mpr hp)).const_div_atTop M
  filter_upwards [eventually_gt_atTop (0:ℝ),
    he.eventually_lt_const (show 0 < π^2 * V / 1000000 by positivity)] with W hW h
  rw [Real.rpow_sub hW, Real.rpow_two,div_div_eq_mul_div] at h
  rw [div_pow]
  apply le_of_mul_le_mul_right _ (pow_pos hW 2)
  convert h.le using 1 <;> field_simp

variable [IsProbabilityMeasure μ]

/-- Uniform confinement under the hard cutoff, in physical width W.
The weight is now the indicator of retaining every step and visiting
the interval at all times, as implemented by the path recursion. -/
theorem Centered.hard_confinement (D : Centered μ)
    {H : Ω → ℝ} (hm : Measurable H) (hn : ∀ z, 0 ≤ H z)
    {p α : ℝ} (hp : 0 < p) (ha : 2 < α*p)
    (hi : Integrable (fun z ↦ H z ^ p) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W in atTop, ∀ (n : ℕ) (y : ℝ), y ∈ Icc (π/4) (3*π/4) →
      exp (-2 + n * (-((π/W)^2 * D.variance) / 2 +
        (π/W)^2 * D.fourth (π/W) / 256 -
        641 * ((∫ z, H z ^ p ∂μ) / W^(α*p)) - C*(π/W)^4)) / 2 ≤
      D.corridor (π/W) (cutoff hm (W^α)) n y := by
  obtain ⟨δ,C,hδ,hC,hs⟩ := D.middle_half
  refine ⟨C,hC,?_⟩
  have hb := cutoff_small D.nondegenerate ha (∫ z, H z ^ p ∂μ)
  have ht : Tendsto (fun W : ℝ ↦ π/W) atTop (nhds 0) := tendsto_id.const_div_atTop π
  filter_upwards [hb, ht.eventually_lt_const hδ, eventually_gt_atTop (0:ℝ)] with W h hδ' hw
  intro n y hy
  have hc := cutoff_cost hm hn hp.le hi hw α
  apply le_trans _ (hs (π/W) (by positivity) hδ'.le _ (hc.trans h) n y hy)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [exp_le_exp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)) _

end

end CriticalAbsorption
