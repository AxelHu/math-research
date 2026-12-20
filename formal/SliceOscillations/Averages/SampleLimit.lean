import SliceOscillations.Averages.OffsetCount

/-! The mass conditioned on a central run has the same asymptotic
density as the unconditioned projection, for each fixed run length. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.SampleLimit

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant CentralRun Displaced OffsetCount Projection Regularized Centred

theorem observe_eq (θ : ℝ) (x : Stream) : observe θ x = obs (Circle.exp θ) x := by
  rw [observe,proj,obs,project,Circle.coe_exp,Complex.mul_re,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]

theorem region_measurable (v : Circle) (y a t : ℝ) (n : ℕ) :
    MeasurableSet (region v y a t n) :=
  ((continuous_project v).comp tiny.code_continuous).measurable measurableSet_closedBall

theorem ratio (v : Circle) (y a : ℝ) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    SignedImage.ratioAt (sigma v) (centre a n y) (t * radius n) =
      p.real (region v y a t n) / width t n := by
  rw [SignedImage.ratioAt,ENNReal.toReal_div,Real.volume_closedBall,
    ENNReal.toReal_ofReal (by exact mul_nonneg (by norm_num) (mul_pos ht (rad_pos n)).le),
    sigma,tiny.projected_law,Measure.map_apply
      ((continuous_project v).comp tiny.code_continuous).measurable measurableSet_closedBall,
    width,mul_assoc]
  rfl

theorem marked (θ y a t : ℝ) (k n : ℕ) :
    let v := Circle.exp θ
    densityAt (Centred.suffix n (centred k)) (width t n) (shift a n (θ,y)) =
      (width t n)⁻¹ * (p.real (region v y a t n ∩ future n k) -
        p.real (region v y a t n) * freq k) := by
  let v := Circle.exp θ
  let w := Centred.suffix n (centred k)
  have eq : (fun x => Boxes.box (width t n) (observe θ x) (centre a n y) * w x) =
      (region v y a t n).indicator (fun x => (width t n)⁻¹ * w x) := by
    funext x
    have iff : centre a n y ∈ Boxes.window (width t n) (observe θ x) ↔
        x ∈ region v y a t n := by
      rw [Boxes.window,show width t n / 2 = t * radius n by unfold width; ring,
        ← Real.closedBall_eq_Icc,region,Set.mem_preimage,mem_closedBall,
        mem_closedBall,dist_comm,observe_eq]
    by_cases h : x ∈ region v y a t n
    · rw [Boxes.box,Set.indicator_of_mem (iff.mpr h),Set.indicator_of_mem h]
    rw [Boxes.box,Set.indicator_of_notMem (iff.not.mpr h),zero_mul,Set.indicator_of_notMem h]
  change (∫ x, Boxes.box (width t n) (observe θ x) (centre a n y) * w x ∂p) = _
  rw [eq,integral_indicator (region_measurable _ _ _ _ _),integral_const_mul,
    show w = Centred.suffix n (centred k) from rfl,CentralRun.on_region]

theorem formula (θ y a : ℝ) {t : ℝ} (ht : 0 < t) (k n : ℕ) :
    sample (Circle.exp θ) y a t k n = 2 * t *
      (SignedImage.ratioAt (sigma (Circle.exp θ)) (centre a n y) (t * radius n) +
        densityAt (Centred.suffix n (centred k)) (width t n) (shift a n (θ,y)) / freq k) := by
  rw [ratio _ _ _ ht,marked,sample]
  unfold width
  have a := (CentralRun.pos k).ne'
  have b := (rad_pos n).ne'
  field_simp
  ring

theorem limit (a : ℝ) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∀ᵐ θ ∂angles, ∀ᵐ y ∂volume,
      Tendsto (sample (Circle.exp θ) y a t k) atTop
        (𝓝 (2*t*((sigma (Circle.exp θ)).rnDeriv volume y).toReal)) := by
  filter_upwards [ae_ae_of_ae_prod (vanish (mark k) a ht)] with θ hθ
  filter_upwards [hθ,Displaced.limit (sigma (Circle.exp θ)) a ht] with y h d
  have c := (d.add (h.div_const (freq k))).const_mul (2*t)
  rw [zero_div,add_zero] at c
  exact c.congr' (Eventually.of_forall fun n => (formula θ y a ht k n).symm)

end SliceOscillations.Averages.SampleLimit
