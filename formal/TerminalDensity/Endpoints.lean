import TerminalDensity.Rows

/-! One-sided control extends to every point of the two closed
sets by continuity of the primitive of the shift density. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.Row
variable {A G w : ℝ → ℝ} {b ρ : ℝ} (r : Row A G w b ρ)
include r

theorem forward {a u v : ℝ} (ha : a ∈ incoming A G w b)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    prim w (v - a) - prim w (u - a) ≤ prim G v - prim G u := by
  let D := {s : ℝ | prim w (v - s) - prim w (u - s) ≤ prim G v - prim G u}
  have hc : IsClosed D := isClosed_le
    ((r.shifts.cont.comp (continuous_const.sub continuous_id)).sub
      (r.shifts.cont.comp (continuous_const.sub continuous_id))) continuous_const
  suffices incoming A G w b ⊆ D from this ha
  apply closure_minimal _ hc
  rintro t ⟨ht, hp, hrow⟩
  change prim w (v - t) - prim w (u - t) ≤ _
  rw [r.shifts.diff, ← intervalIntegral.integral_comp_sub_right, r.output.diff]
  apply mono_interval huv (r.shifts.comp (measurable_id.sub measurable_const) |>.ii u v)
    (r.output.ii u v)
  filter_upwards [hrow] with z hz
  intro hzuv
  by_cases ho : G z < 1
  · by_cases hw : 0 < w (z - t)
    · exact le_trans (le_add_of_nonneg_left hp.le)
        (hz ht ⟨hu.trans hzuv.1.le, hzuv.2.le.trans hv⟩ hp ho hw)
    · exact (le_of_not_gt hw).trans (r.output.nn z)
  · exact (r.shifts.top _).trans (le_of_not_gt ho)

theorem reverse {t u v : ℝ} (ht : t ∈ outgoing A G w b) (htp : 0 < t)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    prim w (t - u) - prim w (t - v) ≤ (v - u) - (prim A v - prim A u) := by
  let D := {s : ℝ | prim w (s - u) - prim w (s - v) ≤ (v - u) - (prim A v - prim A u)}
  have hc : IsClosed D := isClosed_le
    ((r.shifts.cont.comp (continuous_id.sub continuous_const)).sub
      (r.shifts.cont.comp (continuous_id.sub continuous_const))) continuous_const
  rcases ht with ht0 | ht'
  · exact (htp.ne' ht0).elim
  refine closure_minimal ?_ hc ht'
  rintro z ⟨hz, hg, hrow⟩
  change prim w (z - u) - prim w (z - v) ≤ _
  rw [r.shifts.diff, ← intervalIntegral.integral_comp_sub_left, ← r.input.om_diff, r.input.om.diff]
  apply mono_interval huv (r.shifts.comp (measurable_const.sub measurable_id) |>.ii u v)
    (r.input.om.ii u v)
  filter_upwards [hrow] with a ha
  intro hauv
  change w (z - a) ≤ 1 - A a
  by_cases hp : 0 < A a
  · by_cases hw : 0 < w (z - a)
    · have h := ha ⟨hu.trans hauv.1.le, hauv.2.le.trans hv⟩ hz hp hg hw
      linarith
    · exact (le_of_not_gt hw).trans (r.input.om.nn a)
  · linarith [r.shifts.top (z - a)]

theorem right_seed {t : ℝ} (ht : t ∈ incoming A G w b)
    (htb : t < b) (hd : HasDerivAt (prim G) (G t) t) : ρ ≤ G t := by
  have ht0 := (in_range ht).1
  apply right_slope hd htb
  intro u hu
  have hf := r.forward ht ht0 hu.1.le hu.2
  rw [sub_self, prim_zero, sub_zero] at hf
  exact (r.first (u - t) ⟨sub_nonneg.mpr hu.1.le, (sub_le_self _ ht0).trans hu.2⟩).trans hf

theorem left_seed {t : ℝ} (ht : t ∈ outgoing A G w b)
    (ht0 : 0 < t) (hd : HasDerivAt (prim (fun z => 1 - A z)) (1 - A t) t) :
    ρ ≤ 1 - A t := by
  have htb := (r.out_range ht).2
  apply left_slope hd ht0
  intro u hu
  have hf := r.reverse ht ht0 hu.1 hu.2.le htb
  rw [sub_self, prim_zero, sub_zero, ← r.input.om_diff] at hf
  exact (r.first (t - u) ⟨sub_nonneg.mpr hu.2.le, (sub_le_self _ hu.1).trans htb⟩).trans hf

end TerminalDensity.Row
