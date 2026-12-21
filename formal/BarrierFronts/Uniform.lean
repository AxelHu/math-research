import BarrierFronts.Symmetrize

/-!
# A uniform pointwise estimate from an integrated one

Shifting the starting position uniformly to its right and enlarging
the interval by one removes the need for any density of the walk.
-/

namespace BarrierFronts

open Real MeasureTheory Set Filter

noncomputable section

private theorem segment_integral (u v c : ℝ) (h : u ≤ v) :
    (∫ x, (Icc u v).indicator (fun _ ↦ c) x) = (v-u)*c := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h), smul_eq_mul]

def initial (W : ℝ) : Test W where
  f := (Icc (0:ℝ) W).indicator (fun _ ↦ 1)
  measurable := measurable_const.indicator measurableSet_Icc
  bounds x := by by_cases h : x ∈ Icc 0 W <;> simp [h]
  outside _ h := indicator_of_notMem h _

theorem initial_energy {W : ℝ} (hw : 0 < W) : (initial W).energy = W := by
  have he : (fun x ↦ (initial W).f x ^ 2) = (Icc (0:ℝ) W).indicator (fun _ ↦ 1) := by
    funext x
    by_cases h : x ∈ Icc 0 W <;> simp [initial,h]
  rw [Test.energy,he,segment_integral _ _ _ hw.le,sub_zero,mul_one]

namespace Law

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (D : Law μ) [IsProbabilityMeasure μ]

def survival (W : ℝ) : ℕ → Test W
  | 0 => initial W
  | n+1 => D.killed (survival W n)

theorem energy_decay {W U : ℝ} (hw : 0 < W) (hu : 0 ≤ U) (n : ℕ) :
    (D.survival W n).energy ≤ D.factor W U ^ n * W := by
  induction n with
  | zero => simp [survival,initial_energy hw]
  | succ n ih =>
    rw [survival,pow_succ',mul_assoc]
    exact (D.energy_step _ hw U).trans (mul_le_mul_of_nonneg_left ih
      (D.factor_nonnegative hw hu))

theorem translated (n : ℕ) (W x : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (D.survival W n).f x ≤ (D.survival (W+1) n).f (x+s) := by
  induction n generalizing x with
  | zero =>
    by_cases h : x ∈ Icc 0 W
    · have h' : x+s ∈ Icc 0 (W+1) := ⟨add_nonneg h.1 hs.1,add_le_add h.2 hs.2⟩
      simp [survival,initial,h,h']
    · rw [(D.survival W 0).outside _ h]
      exact ((D.survival (W+1) 0).bounds _).1
  | succ n ih =>
    by_cases h : x ∈ Icc 0 W
    · have h' : x+s ∈ Icc 0 (W+1) := ⟨add_nonneg h.1 hs.1,add_le_add h.2 hs.2⟩
      simp only [survival,killed,if_pos h,if_pos h',average]
      let F := D.survival (W+1) n
      have hm : Measurable (fun ω ↦ F.f (x+s + D.X ω)) :=
        F.measurable.comp (measurable_const.add D.measurable)
      have hi : Integrable (fun ω ↦ F.f (x+s + D.X ω)) μ := by
        apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (F.bounds _).1]
        exact (F.bounds _).2
      apply integral_mono_of_nonneg _ hi
      · filter_upwards with ω
        rw [add_right_comm]
        exact ih _
      · exact Eventually.of_forall fun _ ↦ ((D.survival W n).bounds _).1
    · rw [(D.survival W (n+1)).outside _ h]
      exact ((D.survival (W+1) (n+1)).bounds _).1

theorem uniform_bound {W U : ℝ} (hw : 0 < W) (hu : 0 ≤ U) (n : ℕ) (x : ℝ) :
    (D.survival W n).f x ^ 2 ≤ D.factor (W+1) U ^ n * (W+1) := by
  let c := (D.survival W n).f x ^ 2
  let F := D.survival (W+1) n
  apply le_trans _ (D.energy_decay (by positivity : 0 < W+1) hu n)
  have he : (∫ y, (Icc x (x+1)).indicator (fun _ ↦ c) y) = c := by
    rw [segment_integral _ _ _ (by linarith)]
    ring
  change c ≤ F.energy
  rw [← he]
  apply integral_mono_of_nonneg _ F.integrable_sq
  · filter_upwards with y
    by_cases hy : y ∈ Icc x (x+1)
    · rw [indicator_of_mem hy]
      have ht := D.translated n W x (s := y-x)
        ⟨by linarith [hy.1],by linarith [hy.2]⟩
      rw [add_sub_cancel] at ht
      exact pow_le_pow_left₀ ((D.survival W n).bounds _).1 ht 2
    · rw [indicator_of_notMem hy]
      exact sq_nonneg _
  · filter_upwards with y
    exact indicator_nonneg (fun _ _ ↦ sq_nonneg _) y

end Law

end

end BarrierFronts
