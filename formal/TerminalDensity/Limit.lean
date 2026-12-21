import TerminalDensity.Triad

/-! Passing to the initial angular rates. At a support point with
zero activity, use the reflected inequality before interchanging
the two conditional quantifiers. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

def Sees (A B m : ℝ → ℝ) (t : ℝ) :=
  ∀ᵐ u : ℝ, 0 < t → t < u → u ∈ used m → 0 < A t →
    min 1 (A t + m u) ≤ B (2*u-t)

def low (m : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  (used m).indicator (fun u => min 1 (c + m u))

theorem Profile.low {m : ℝ → ℝ} (hm : Profile m) {c : ℝ} (hc : 0 ≤ c) :
    Profile (TerminalDensity.low m c) := by
  refine ⟨(measurable_const.min (measurable_const.add hm.meas)).indicator
    (closed_used m).measurableSet, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ used m
    · rw [TerminalDensity.low, indicator_of_mem h]
      exact le_min zero_le_one (add_nonneg hc (hm.nn x))
    · rw [TerminalDensity.low, indicator_of_notMem h]
  · intro x
    by_cases h : x ∈ used m
    · rw [TerminalDensity.low, indicator_of_mem h]
      exact min_le_left _ _
    · rw [TerminalDensity.low, indicator_of_notMem h]
      exact zero_le_one

namespace Triad
variable {A B m : ℝ → ℝ} (r : Triad A B m)
include r

theorem sees : ∀ᵐ t : ℝ, Sees A B m t := by
  let H : ℝ × ℝ → Prop := fun z =>
    0 < z.2 → z.2 < z.1 → z.1 ∈ used m → A z.2 ≤ B (2*z.1-z.2)
  have hmeas : MeasurableSet {z | H z} := by
    apply (measurableSet_lt measurable_const measurable_snd).imp
    apply (measurableSet_lt measurable_snd measurable_fst).imp
    apply ((closed_used m).measurableSet.preimage measurable_fst).imp
    exact measurableSet_le (r.input.meas.comp measurable_snd)
      (r.output.meas.comp ((measurable_const.mul measurable_fst).sub measurable_snd))
  have hr : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), H z := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    filter_upwards with u
    by_cases hu : u ∈ used m
    · filter_upwards [r.centre hu] with t ht
      exact fun hp hlt _ => ht ⟨hp, hlt⟩
    · exact Eventually.of_forall fun _ _ _ h => (hu h).elim
  have hs : ∀ᵐ t : ℝ, ∀ᵐ u : ℝ, H (u,t) := sections_rev hr
  filter_upwards [hs, Measure.ae_ae_of_ae_prod r.add] with t ht ht'
  filter_upwards [ht, ht'] with u hu hu'
  intro hp hlt hsup ha
  rcases lt_or_ge 0 (m u) with hm | hm
  · exact hu' hp hlt ha hm
  · exact (min_le_right _ _).trans
      ((add_le_of_nonpos_right hm).trans (hu hp hlt hsup))

theorem low_at_zero {t : ℕ → ℝ} {a c b : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hca : c < a)
    (ht : ∀ n, 0 < t n ∧ Sees A B m (t n))
    (ht0 : Tendsto t atTop (𝓝 0)) (ha : Tendsto (fun n => A (t n)) atTop (𝓝 a)) :
    ∀ᵐ u : ℝ, u ∈ Ioo 0 b → u ∈ used m → min 1 (c + m u) ≤ B (2*u) := by
  have hlow := r.active.low hc.le
  suffices he : ∀ᵐ u : ℝ, u ∈ Ioo 0 b → low m c u ≤ B (2*u-0) by
    filter_upwards [he] with u hu
    intro hu' hm
    simpa only [low, indicator_of_mem hm, sub_zero] using hu hu'
  apply ae_of_differences hlow (r.output.affine 0) le_rfl hb
  intro l v hl hlv _
  apply ge_of_tendsto ((r.output.affine_cont l v).tendsto 0 |>.comp ht0)
  filter_upwards [ht0.eventually (gt_mem_nhds hl), ha.eventually (lt_mem_nhds hca)]
    with n hn hAn
  apply diff_le hlow (r.output.affine (t n)) hlv.le
  filter_upwards [(ht n).2] with u hu
  intro hu'
  change c < A (t n) at hAn
  change t n < l at hn
  by_cases h : u ∈ used m
  · rw [low, indicator_of_mem h]
    exact (min_le_min le_rfl (add_le_add_left hAn.le _)).trans
      (hu (ht n).1 (hn.trans hu'.1) h (hc.trans hAn))
  · rw [low, indicator_of_notMem h]
    exact r.output.nn _

theorem at_zero {t : ℕ → ℝ} {a b : ℝ} (hb : 0 ≤ b) (ha0 : 0 < a)
    (ht : ∀ n, 0 < t n ∧ Sees A B m (t n))
    (ht0 : Tendsto t atTop (𝓝 0)) (ha : Tendsto (fun n => A (t n)) atTop (𝓝 a)) :
    ∀ᵐ u : ℝ, u ∈ Ioo 0 b → u ∈ used m → min 1 (a + m u) ≤ B (2*u) := by
  have h : ∀ᵐ u : ℝ, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < a →
      u ∈ Ioo 0 b → u ∈ used m → min 1 ((q : ℝ) + m u) ≤ B (2*u) := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < a
    · filter_upwards [r.low_at_zero hb hq.1 hq.2 ht ht0 ha] with u hu
      exact fun _ _ => hu
    · exact Eventually.of_forall (fun _ hp hlt => (hq ⟨hp, hlt⟩).elim)
  filter_upwards [h] with u hu
  intro hu' hm
  by_contra! hc
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hc
  obtain ⟨q, hq, hqa⟩ := exists_rat_btwn (max_lt ha0 (sub_lt_iff_lt_add.mpr h₂))
  exact (hu q ((le_max_left _ _).trans_lt hq) hqa hu' hm).not_gt
    (lt_min h₁ (sub_lt_iff_lt_add.mp ((le_max_right _ _).trans_lt hq)))

end Triad
end TerminalDensity
