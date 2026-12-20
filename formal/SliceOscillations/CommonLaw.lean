import SliceOscillations.Rotation
import SliceOscillations.Relative

/-! The upper count intensity is independent of the angle almost
everywhere. Its multiples of the observed density give the local laws. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.CommonLaw

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open Envelope WindowDensity Relative

theorem lower {v : Circle} (ac : sigma v ≪ volume) (pos : 0 < peak v) :
    peak v ≤ intensity v := by
  have h := (GPCountBasis.all_open ac pos).mono
    (fun _ he => he univ isOpen_univ)
  simp only [measure_univ,mul_one] at h
  have cut := lintegral_mono_ae h
  rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),Measure.lintegral_rnDeriv ac,
    measure_univ,mul_one] at cut
  exact cut

def density (v : Circle) := (sigma v).rnDeriv volume

structure Typical (v : Circle) (C : ℝ≥0∞) : Prop where
  length_pos : 0 < volume (N v)
  recurrent : volume (N v) ≤ peak v
  peak_le : peak v ≤ C
  forward : sigma v ≪ volume.restrict (N v)
  reverse : volume.restrict (N v) ≪ sigma v
  total_density : ∀ᵐ y ∂volume, high v y univ = C * density v y
  local_law : ∀ᵐ y ∂volume.restrict (N v),
    0 < C * density v y ∧ Law v y (C * density v y)

theorem typical :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≤ 50 ∧ ∀ᵐ θ : ℝ, Typical (Circle.exp θ) C := by
  obtain ⟨C,fixed⟩ := Rotation.constant intensity (measurable_intensity Rotation.e.continuous) bound
    (fun v => WindowIntegral.monotone v 1)
  have many : ∀ᵐ θ : ℝ, Typical (Circle.exp θ) C := by
    filter_upwards [fixed,GPLocalSlices.almost_everywhere,GPMultiplicity.recurrent_length]
      with θ h s back
    let v := Circle.exp θ
    have eq : intensity v = C := h.1
    have same (k : ℕ) : intensity (v * spin k) = intensity v := (h.2 k).trans eq.symm
    have ac : sigma v ≪ volume := s.1.trans Measure.absolutelyContinuous_restrict
    have pos : 0 < peak v := s.2.2.1.trans_le back
    have cap := (lower ac pos).trans_eq eq
    have cp := pos.trans_le cap
    have finite : C ≠ ∞ := eq ▸ Envelope.finite v
    have full := WindowDensity.total ac same
    have upper := WindowDensity.all_closed ac same
    rw [eq] at full upper
    refine ⟨s.2.2.1,back,cap,s.1,s.2.1,full,?_⟩
    have dense := (Measure.rnDeriv_pos ac).filter_mono s.2.1.ae_le
    filter_upwards [s.2.2.2,dense,ae_restrict_of_ae full,ae_restrict_of_ae upper,
      ae_restrict_of_ae (Measure.rnDeriv_lt_top (sigma v) volume)] with y sy d a u fin
    refine ⟨pos_iff_ne_zero.mpr (mul_ne_zero cp.ne' d.ne'),
      ⟨ENNReal.mul_ne_top finite fin.ne,a,?_,u⟩⟩
    rw [← sy.2.2.1]
    exact Measure.support_mem_ae
  obtain ⟨θ,h,k⟩ := (many.and fixed).exists
  exact ⟨C,(h.length_pos.trans_le h.recurrent).trans_le h.peak_le,
    k.1.ge.trans (Envelope.bound _),many⟩

end SliceOscillations.CommonLaw
