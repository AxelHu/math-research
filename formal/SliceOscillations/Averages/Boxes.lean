import SliceOscillations.Averages.Projection

/-! The exact overlap integral for two projected boxes.
Closed windows agree with the balls in the differentiation theorem. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Boxes

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

open Tent

def window (d a : ℝ) := Icc (a-d/2) (a+d/2)

def box (d a : ℝ) : ℝ → ℝ := (window d a).indicator (fun _ => d⁻¹)

theorem measurable_box (d : ℝ) : Measurable (fun z : ℝ × ℝ => box d z.1 z.2) := by
  have m : MeasurableSet {z : ℝ × ℝ | z.1-d/2 ≤ z.2 ∧ z.2 ≤ z.1+d/2} :=
    (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
  exact measurable_const.indicator m

theorem box_bound {d : ℝ} (hd : 0 < d) (a y : ℝ) : |box d a y| ≤ d⁻¹ := by
  by_cases h : y ∈ window d a
  · rw [box,Set.indicator_of_mem h,abs_of_pos (inv_pos.mpr hd)]
  rw [box,Set.indicator_of_notMem h,abs_zero]
  positivity

def overlap (d a b : ℝ) (y : ℝ) := box d a y * box d b y

theorem intersection (d a b : ℝ) : overlap d a b =
    (window d a ∩ window d b).indicator (fun _ => d⁻¹ * d⁻¹) := by
  funext y
  by_cases ha : y ∈ window d a <;> by_cases hb : y ∈ window d b <;>
    simp [overlap,box,ha,hb]

theorem integrable (d a b : ℝ) : Integrable (overlap d a b) := by
  rw [intersection,window,window,Icc_inter_Icc]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := d⁻¹ * d⁻¹) measure_Icc_lt_top.ne)

theorem length (d a b : ℝ) :
    volume.real (window d a ∩ window d b) = max 0 (d - |a-b|) := by
  rw [window,window,Icc_inter_Icc,Real.volume_real_Icc,max_comm]
  rcases le_total a b with h|h
  · rw [max_eq_right (show a-d/2 ≤ b-d/2 by linarith),
      min_eq_left (show a+d/2 ≤ b+d/2 by linarith),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring_nf
  rw [max_eq_left (show b-d/2 ≤ a-d/2 by linarith),
    min_eq_right (show b+d/2 ≤ a+d/2 by linarith),
    abs_of_nonneg (sub_nonneg.mpr h)]
  ring_nf

theorem area (d a b : ℝ) : ∫ y, overlap d a b y = tent d (a-b) := by
  have h : MeasurableSet (window d a ∩ window d b) := measurableSet_Icc.inter measurableSet_Icc
  rw [intersection,integral_indicator h,
    setIntegral_const,smul_eq_mul,length,tent]
  ring

theorem positive {d : ℝ} (hd : 0 < d) (a b y : ℝ) : 0 ≤ overlap d a b y := by
  rw [intersection]
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

end SliceOscillations.Averages.Boxes
