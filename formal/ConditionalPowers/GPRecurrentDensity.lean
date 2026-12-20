import ConditionalPowers.GPProjectedCylinders
import ConditionalPowers.GPRotationRecurrence
import Mathlib.MeasureTheory.Covering.Besicovitch

/-! Lower density of every projected full-measure set at every point
of the projected attractor, along the same recurrent radii. -/

noncomputable section
set_option maxHeartbeats 850000
namespace ConditionalPowers.GPRecurrentDensity

open Set Function Filter Topology Metric MeasureTheory GaussianPins
open scoped ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPExceptionalTopology GPRotationRecurrence

theorem length_lower {v : Circle} {δ : ℝ≥0∞} (h : v ∉ near δ)
    (B : Set ℝ) (mB : MeasurableSet B) (full : sigma v Bᶜ = 0) : δ ≤ volume B := by
  by_contra! loss
  apply h
  obtain ⟨U,sub,op,small⟩ := B.exists_isOpen_lt_of_lt δ loss
  let C := project v ⁻¹' B
  have mc : MeasurableSet C := (continuous_project v).measurable mB
  have zero : tiny.natural Cᶜ = 0 := by
    rw [sigma,Measure.map_apply (continuous_project v).measurable mB.compl] at full
    exact full
  obtain ⟨A,inside,cp,diff⟩ := mc.exists_isCompact_diff_lt
    (measure_ne_top tiny.natural C) ((zero_le _).trans_lt loss).ne'
  refine ⟨A,U,cp,op,image_subset_iff.mpr (inside.trans (preimage_mono sub)),?_,small⟩
  have bound : Aᶜ ⊆ C \ A ∪ Cᶜ := by tauto_set
  apply lt_of_le_of_lt ((measure_mono bound).trans (measure_union_le ..))
  rw [zero,add_zero]
  exact diff

def r (n : ℕ) : ℝ := 25 * radius n

/-- The lower bound holds at any point of the image. Choose any one
address above that point. The conditional argument works on its entire
prefix cylinder, regardless of all other addresses above the point. -/
theorem scale_lower {v : Circle} {δ : ℝ≥0∞} (n : ℕ) (h : v * spin n ∉ near δ)
    {Z : Set ℝ} (mZ : MeasurableSet Z) (zero : sigma v Z = 0)
    {y : ℝ} (hy : y ∈ N v) :
    δ ≤ ENNReal.ofReal (scale n) * volume (Zᶜ ∩ closedBall y (r n)) := by
  obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hy
  let w := addr n x
  have hx : x ∈ symbolic w := fun _ => rfl
  let A := Zᶜ ∩ closedBall (obs v x) (r n)
  have ma : MeasurableSet A := mZ.compl.inter measurableSet_closedBall
  have zero' := pull_null v w Z mZ zero
  have carried := (SharpLocalClock.carried (v*spin n)).2
  have full : sigma (v*spin n) (branch v w ⁻¹' A)ᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp zero',carried] with z hz hc
    exact fun no => no ⟨hz,contained v w x hx (mem_image_of_mem _ hc)⟩
  have bound := length_lower h _ ((continuous_branch v w).measurable ma) full
  rw [length] at bound
  exact bound

theorem normalized (Z : Set ℝ) (y : ℝ) (n : ℕ) :
    ENNReal.ofReal (scale n) * volume (Zᶜ ∩ closedBall y (r n)) =
      50 * (volume (Zᶜ ∩ closedBall y (r n)) / volume (closedBall y (r n))) := by
  let a := volume (Zᶜ ∩ closedBall y (r n))
  let b := volume (closedBall y (r n))
  have h : 0 < r n := mul_pos (by norm_num) (rad_pos n)
  have nz : b ≠ 0 := by
    unfold b
    rw [Real.volume_closedBall]
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * r n)).ne'
  have fin : b ≠ ∞ := by
    unfold b
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top
  have factor : ENNReal.ofReal (scale n) * b = 50 := by
    unfold b
    rw [Real.volume_closedBall,← ENNReal.ofReal_mul (scale_pos n).le]
    have unit : scale n * (2 * r n) = 50 := by
      unfold r radius
      have pn := (scale_pos n).ne'
      field_simp
      ring
    rw [unit]
    norm_num
  change ENNReal.ofReal (scale n) * a = 50 * (a / b)
  rw [← factor,mul_assoc,mul_comm b,ENNReal.div_mul_cancel nz fin]

theorem shrinks : Tendsto r atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
    show 0 < r n from mul_pos (by norm_num) (rad_pos n)⟩
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 125))
  simpa only [mul_zero] using h.const_mul 25

/-- Any sigma-null Borel set is Lebesgue-null inside the image. -/
theorem transfer {v : Circle} (freq : frequent v) :
    (volume.restrict (N v)) ≪ sigma v := by
  obtain ⟨δ,positive,returns⟩ := freq
  intro A zero
  obtain ⟨Z,sub,mZ,hZ⟩ := exists_measurable_superset_of_null zero
  apply measure_mono_null sub
  rw [Measure.restrict_apply mZ]
  apply measure_eq_zero_iff_ae_notMem.mpr
  have density := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet
    (volume : Measure ℝ) mZ.compl
  filter_upwards [density] with y limit
  rintro ⟨hz,hy⟩
  rw [Set.indicator_of_notMem (show y ∉ Zᶜ from not_not.mpr hz)] at limit
  have tend : Tendsto (fun n => 50 * (volume (Zᶜ ∩ closedBall y (r n)) /
      volume (closedBall y (r n)))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ENNReal.Tendsto.const_mul (limit.comp shrinks) (Or.inr (by norm_num : (50 : ℝ≥0∞) ≠ ∞))
  obtain ⟨n,hn,small⟩ := (returns.and_eventually
    (tend.eventually (gt_mem_nhds positive))).exists
  have bound := scale_lower n hn mZ hZ hy
  rw [normalized] at bound
  exact small.not_ge bound

end ConditionalPowers.GPRecurrentDensity
