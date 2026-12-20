import SliceOscillations.Averages.Along

/-! Once a level subsequence reaches the common peak count, every
accumulation direction of its tails has length at least the peak factor. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Peaks

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open GPExceptionalDirections Projection

theorem necessary {v u : Circle} {y : ℝ} {C : ℝ≥0∞}
    (law : Intervals.Law v y) (positive : CommonLaw.density v y ≠ 0)
    (finite : CommonLaw.density v y ≠ ∞) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (angle : Tendsto (fun j => v * spin (s j)) atTop (𝓝 u))
    (hits : Tendsto (fun j => budget v (s j) y) atTop (𝓝 (C * CommonLaw.density v y))) :
    C ≤ volume (N u) := by
  apply (ENNReal.mul_le_mul_iff_left positive finite).mp
  exact hits.limsup_eq.symm.trans_le (Along.limit law finite hs angle)

theorem realized {v : Circle} {C : ℝ≥0∞} (good : CommonLaw.Typical v C)
    (offsets : ∀ᵐ y ∂volume, Intervals.Law v y) :
    ∃ u : Circle, C ≤ volume (N u) := by
  have ne : volume.restrict (N v) ≠ 0 := by
    intro h
    have e : volume.restrict (N v) univ = 0 := by rw [h]; rfl
    rw [Measure.restrict_apply_univ] at e
    exact good.length_pos.ne' e
  letI : NeZero (volume.restrict (N v)) := ⟨ne⟩
  obtain ⟨y,⟨pos,law⟩,cells,fin⟩ :=
    (good.local_law.and ((ae_restrict_of_ae offsets).and
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top (sigma v) volume)))).exists
  obtain ⟨i,strict,hit⟩ := Maximizing.attain law pos
  obtain ⟨u,j,inc,lim⟩ := CompactSpace.tendsto_subseq (fun n => v * spin (i n))
  have nz : CommonLaw.density v y ≠ 0 := by
    intro h
    rw [h,mul_zero] at pos
    exact lt_irrefl _ pos
  exact ⟨u,necessary cells nz fin.ne (strict.tendsto_atTop.comp inc.tendsto_atTop)
    lim (hit.comp inc.tendsto_atTop)⟩

theorem common {C : ℝ≥0∞} (many : ∀ᵐ θ : ℝ, CommonLaw.Typical (Circle.exp θ) C) :
    (∃ u : Circle, C ≤ volume (N u)) ∧ C ≤ ENNReal.ofReal (2 * Disk.R) := by
  have angle_ne : angles ≠ 0 := by
    intro h
    have e : angles univ = 0 := by rw [h]; rfl
    rw [angles,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero] at e
    exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' e
  letI : NeZero angles := ⟨angle_ne⟩
  obtain ⟨θ,h,t⟩ := (Intervals.all.and (ae_restrict_of_ae many)).exists
  exact ⟨realized t h,Disk.common many⟩

theorem sharpened :
    ∃ C : ℝ≥0∞, 0 < C ∧ (∃ u : Circle, C ≤ volume (N u)) ∧
      C ≤ ENNReal.ofReal (2 * Disk.R) ∧ ∀ᵐ θ : ℝ, CommonLaw.Typical (Circle.exp θ) C := by
  obtain ⟨C,pos,_,many⟩ := CommonLaw.typical
  exact ⟨C,pos,(common many).1,(common many).2,many⟩

end SliceOscillations.Averages.Peaks
