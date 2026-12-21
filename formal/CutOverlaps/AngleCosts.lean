import CutOverlaps.AngleAtoms

/-! Entropy over light cells pays at least the defining threshold
per unit mass. On the heavy event the conditional entropy after
restriction pays at most the same threshold. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Angles
open Components Cells

theorem bits_tolerance (t : ℝ) : bits (tolerance t) = t := by
  rw [bits,tolerance,Real.log_rpow (by norm_num : (0:ℝ) < 2),neg_mul,neg_neg,
    mul_div_cancel_right₀ _ log_two_pos.ne']

theorem bits_shift (t : ℝ) {z : ℝ} (pos : 0 < z) :
    bits (tolerance t*z) = t + bits z := by
  calc
    bits (tolerance t*z) = bits (tolerance t) + bits z := by
      unfold bits
      rw [Real.log_mul (tolerance_pos _).ne' pos.ne',neg_add,add_div]
    _ = _ := by rw [bits_tolerance]

theorem bits_mono {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) :
    bits b ≤ bits a :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ha ab)) log_two_pos.le

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Cells Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {t : ℝ}

theorem light_cost (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Cells Ω) (t : ℝ) :
    μ.real (heavy μ X Y t)ᶜ * t ≤ entropy μ univ X Y := by
  have m := (heavy_measurable μ X Y t).compl
  have le : ((heavy μ X Y t)ᶜ).indicator (fun _ => t) ≤ᵐ[μ] score μ univ X Y := by
    filter_upwards [live_ae μ (Y.pair X)] with x hx
    simp only [score,pointCost,univ_inter]
    have a : μ.real ((Y.pair X).atPoint x) ≤ μ.real (Y.atPoint x) :=
      measureReal_mono inter_subset_left
    by_cases h : x ∈ (heavy μ X Y t)ᶜ
    · rw [indicator_of_mem h,le_sub_iff_add_le,←bits_shift _ (hx.trans_le a)]
      exact bits_mono hx (not_lt.mp h)
    rw [indicator_of_notMem h]
    exact sub_nonneg.mpr (bits_mono hx a)
  have cost := integral_mono_ae ((integrable_const _).indicator m)
    (score_integrable μ univ X Y) le
  rw [integral_indicator m,setIntegral_const,smul_eq_mul] at cost
  rwa [entropy,setIntegral_univ]

theorem heavy_score (x : Ω) (hx : x ∈ heavy μ X Y t) :
    score μ (heavy μ X Y t) X Y x ≤ t := by
  let H := heavy μ X Y t
  have low : tolerance t * μ.real (Y.atPoint x) < μ.real ((Y.pair X).atPoint x) := hx
  have pos := (mul_nonneg (tolerance_pos _).le measureReal_nonneg).trans_lt low
  have left : 0 < μ.real (H ∩ Y.atPoint x) :=
    pos.trans_le (measureReal_mono (subset_inter (heavy_contains x hx) inter_subset_left))
  have localMass : tolerance t * μ.real (H ∩ Y.atPoint x) ≤ μ.real ((Y.pair X).atPoint x) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right) (tolerance_pos _).le).trans low.le
  rw [score,pointCost,pointCost,inter_eq_self_of_subset_right (heavy_contains x hx),
    sub_le_iff_le_add]
  exact (bits_mono (mul_pos (tolerance_pos _) left) localMass).trans_eq (bits_shift _ left)

end CutOverlaps.Angles
