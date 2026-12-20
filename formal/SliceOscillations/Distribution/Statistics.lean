import SliceOscillations.Distribution.LengthLaw

/-! The angular mean is strictly between zero and the essential
supremum. A typical projection has recurrent length bounded by the same
constant as the upper count law. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Statistics

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles LengthLaw

def topLength := essSup phase (volume : Measure Torus)

theorem nonneg (x : Torus) : 0 ≤ phase x := (Angles.bound _).1

theorem ae_cap : ∀ᵐ x : Torus, phase x ≤ topLength :=
  ae_le_essSup (isBoundedUnder_of_eventually_le (a := 25) (ae_of_all _ fun x =>
    (Angles.bound (e x)).2))

theorem cap_le {u : ℝ} (h : ∀ᵐ x : Torus, phase x ≤ u) : topLength ≤ u :=
  limsup_le_of_le (isCoboundedUnder_le_of_le _ nonneg) h

theorem cap_pos : 0 < topLength := by
  obtain ⟨_,p,h⟩ := (LengthLaw.pos.and ae_cap).exists
  exact p.trans_le h

theorem integrable : Integrable phase volume := by
  refine (integrable_const (25 : ℝ)).mono' phase_meas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg x)]
  exact (Angles.bound (e x)).2

theorem pos : 0 < value id := by
  apply div_pos _ measureReal_univ_pos
  change 0 < ∫ x : Torus, phase x
  refine (integral_nonneg nonneg).lt_of_ne ?_
  intro eq
  have h := (integral_eq_zero_iff_of_nonneg nonneg integrable).mp eq.symm
  obtain ⟨_,p,z⟩ := (LengthLaw.pos.and h).exists
  exact p.ne' z

theorem strict : value id < topLength := by
  change (∫ x : Torus, phase x) / (volume : Measure Torus).real univ < topLength
  have eq : (∫ _x : Torus, topLength) = topLength * (volume : Measure Torus).real univ := by
    rw [integral_const,smul_eq_mul,mul_comm _ topLength]
  rw [div_lt_iff₀ measureReal_univ_pos,← eq]
  have i : Integrable (fun _ : Torus => topLength) volume := integrable_const _
  refine (integral_mono_ae integrable i ae_cap).lt_of_ne ?_
  intro eq
  have a := (integral_eq_iff_of_ae_le integrable i ae_cap).mp eq
  apply (short cap_pos).ne'
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [a] with x h using (show phase x = topLength from h).not_lt

theorem common {C : ℝ≥0∞} (fin : C ≠ ∞)
    (typ : ∀ᵐ θ : ℝ, CommonLaw.Typical (Circle.exp θ) C) :
    topLength ≤ C.toReal := by
  apply cap_le
  filter_upwards [toTorus (P := fun v => CommonLaw.Typical v C) typ] with x h
  exact ENNReal.toReal_mono fin (h.recurrent.trans h.peak_le)

end SliceOscillations.Distribution.Statistics
