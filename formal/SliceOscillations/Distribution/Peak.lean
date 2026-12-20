import SliceOscillations.Distribution.Statistics

/-! The moving length has almost sure upper limit equal to its
essential supremum. This assertion concerns the moving projection,
not the hit counts. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Peak

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Angles LengthLaw Statistics

theorem as_real (v : Circle) : ENNReal.ofReal (len v) = volume (N v) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) (N_length v))

theorem tail (x : Torus) (n : ℕ) :
    tailLength (e x) n = ENNReal.ofReal (phase (x+n • Rotation.shift)) := by
  rw [phase,Rotation.step,as_real,tailLength]

theorem measurable : Measurable (fun x : Torus => peak (e x)) := by
  unfold peak
  apply Measurable.limsup
  intro n
  simp only [tail]
  exact (phase_meas.comp (measurable_id.add measurable_const)).ennreal_ofReal

theorem invariant (v : Circle) : peak v = peak (v * spin 1) := by
  rw [peak,peak,UpperLimits.shift (tailLength v) 1]
  congr 1
  funext n
  rw [tailLength,tailLength,spin_add,← mul_assoc]

theorem upper :
    ∀ᵐ x : Torus, peak (e x) ≤ ENNReal.ofReal topLength := by
  have many : ∀ᵐ x : Torus, ∀ n : ℕ, phase (x + n • Rotation.shift) ≤ topLength := by
    refine ae_all_iff.mpr fun n => ?_
    exact (measurePreserving_add_right volume (n • Rotation.shift)).quasiMeasurePreserving.ae
      (p := fun x => phase x ≤ topLength) ae_cap
  filter_upwards [many] with x h
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
  rw [tail]
  exact ENNReal.ofReal_le_ofReal (h n)

theorem equality : ∀ᵐ θ : ℝ, peak (Circle.exp θ) = ENNReal.ofReal topLength := by
  obtain ⟨c,h⟩ := Rotation.constant peak measurable
    (fun v => (peak_le v).trans (by norm_num)) (fun v => (invariant v).le)
  have fixed : ∀ᵐ θ : ℝ, peak (Circle.exp θ) = c := h.mono fun _ a => a.1
  obtain ⟨_,u,r⟩ := (upper.and (toTorus (P := fun v => peak v = c) fixed)).exists
  have le : c ≤ ENNReal.ofReal topLength := r ▸ u
  have cfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top le
  have low : ∀ᵐ θ : ℝ, len (Circle.exp θ) ≤ c.toReal := by
    filter_upwards [fixed,GPMultiplicity.recurrent_length] with θ a b
    exact ENNReal.toReal_mono cfin (b.trans_eq a)
  have b := cap_le (toTorus (P := fun v => len v ≤ c.toReal) low)
  have ge := ENNReal.ofReal_le_ofReal b
  rw [ENNReal.ofReal_toReal cfin] at ge
  exact fixed.mono fun _ a => a.trans (le_antisymm le ge)

end SliceOscillations.Distribution.Peak
