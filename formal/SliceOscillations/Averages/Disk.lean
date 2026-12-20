import SliceOscillations.Averages.Intervals

/-! The common upper-limit factor is bounded by the diameter of the
circumscribed disk. This uses every inverse branch, including misses. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Disk

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open GPExceptionalDirections Projection

def R : ℝ := 6 * Real.sqrt 2 / (1-(125:ℝ)⁻¹)

theorem pos : 0 < R := div_pos (by positivity) (by norm_num)

theorem alphabet (a : Letter) : ‖tiny.digit a‖ ≤ 6 * Real.sqrt 2 := by
  have h (j : Fin (2*6+1)) : (coord j : ℝ)^2 ≤ 6^2 := by
    have u := coord_bound (m := 6) j
    norm_num at u
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) u 2
  have p : 0 ≤ 6 * Real.sqrt 2 := by positivity
  refine le_of_sq_le_sq ?_ p
  rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,Real.sq_sqrt (by norm_num)]
  change (coord (GaussianPins.pair 6 a).1 : ℝ) * (coord (GaussianPins.pair 6 a).1 : ℝ) +
    (coord (GaussianPins.pair 6 a).2 : ℝ) * (coord (GaussianPins.pair 6 a).2 : ℝ) ≤ _
  nlinarith [h (GaussianPins.pair 6 a).1,h (GaussianPins.pair 6 a).2]

theorem inside_disk (x : Stream) : ‖tiny.code x‖ ≤ R := by
  let sharp : GaussianPins.System 169 :=
    { tiny with C := 6 * Real.sqrt 2, hC := by positivity, bd := alphabet }
  exact sharp.code_bound x

theorem contains {v : Circle} {y : ℝ} {n : ℕ} {w : Word n}
    (hw : w ∈ hit v y univ n) : OffsetCount.address v y w ∈ Icc (-R) R := by
  have h := hit_iff.mp hw
  rw [Y_eq] at h
  obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩ := h
  rw [OffsetCount.address,GPProjectedCylinders.branch,OffsetCount.base,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (rad_pos n).ne']
  exact abs_le.mp ((projection_le _ _).trans (inside_disk x))

theorem upper {v : Circle} {y : ℝ} (law : Intervals.Law v y) :
    high v y univ ≤ ENNReal.ofReal (2*R) * CommonLaw.density v y := by
  have cmp (n : ℕ) : localBudget v univ n y ≤ ENNReal.ofReal (Offsets.interval v y (-R) R n) := by
    rw [localBudget,weight,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),Offsets.interval,OffsetCount.mass]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Nat.cast_le.mpr (Finset.card_le_card
      (fun _ hw => Offsets.selected_iff.mpr (contains hw)))
  have a := ENNReal.tendsto_ofReal (law (-R) R (by linarith [pos]))
  refine (limsup_le_limsup (Eventually.of_forall cmp)).trans (a.limsup_eq.trans_le ?_)
  rw [show R - -R = 2*R by ring,Offsets.density,
    ENNReal.ofReal_mul (mul_nonneg (by norm_num) pos.le)]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

theorem common {C : ℝ≥0∞} (many : ∀ᵐ θ : ℝ, CommonLaw.Typical (Circle.exp θ) C) :
    C ≤ ENNReal.ofReal (2 * R) := by
  have angle_ne : angles ≠ 0 := by
    intro h
    have e : angles univ = 0 := by rw [h]; rfl
    rw [angles,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero] at e
    exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' e
  letI : NeZero angles := ⟨angle_ne⟩
  obtain ⟨θ,h,t⟩ := (Intervals.all.and (ae_restrict_of_ae many)).exists
  let v := Circle.exp θ
  have ac : sigma v ≪ volume := t.forward.trans Measure.absolutelyContinuous_restrict
  have cmp : ∀ᵐ y ∂volume, C * CommonLaw.density v y ≤
      ENNReal.ofReal (2*R) * CommonLaw.density v y := by
    filter_upwards [h,t.total_density] with y hy he using he.symm.trans_le (upper hy)
  have a := lintegral_mono_ae cmp
  unfold CommonLaw.density at a
  rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
    lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
    Measure.lintegral_rnDeriv ac,measure_univ,mul_one,mul_one] at a
  exact a

end SliceOscillations.Averages.Disk
