import RealMultipliers.Disk

/-! Periodic points of the three maps are on the nonnegative real segment.
The derivative bound there gives the exact periodic maximum at every length. -/
noncomputable section
open Filter Topology Set
namespace RealMultipliers.Example
open Letter

def segment : Set ℂ := Complex.ofReal '' Icc 0 1

theorem segment_closed : IsClosed segment :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed

namespace Parameters
variable {r b c : ℝ} {z : ℂ} (A : Parameters r b c)
include A

theorem segment_letter (i : Letter) : MapsTo (maps r b c i) segment segment := by
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
  have hr := A.pos
  have hb := A.first
  have hc := A.second
  have hm := mul_le_of_le_one_right hr.le hx'
  cases i with
  | R => exact ⟨r*x, ⟨by positivity, hm.trans A.small.le⟩, (action_R r b c x).point.symm⟩
  | G => exact ⟨r*x+c, ⟨by positivity, by linarith [A.right]⟩, (action_G r b c x).point.symm⟩
  | F =>
    refine ⟨r*x/(1+b*x), ⟨by positivity, ?_⟩, (action_F A hx).point.symm⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [A.small]

theorem segment_word (w : List Letter) : MapsTo (word (maps r b c) w) segment segment := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact (A.segment_letter i).comp ih

theorem segment_fixed {w : List Letter} (hw : w ≠ []) (hz : z ∈ disk)
    (hf : word (maps r b c) w z = z) : z ∈ segment := by
  have ht := ((A.family.embeds w hw).attracting disk_domain hz hf).converges
    (show (0:ℂ) ∈ disk by simp)
  have hzero : (0:ℂ) ∈ segment := ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩
  exact segment_closed.mem_of_tendsto ht
    (Eventually.of_forall fun n => (A.segment_word w).iterate n hzero)

theorem segment_bound (i : Letter) (hz : z ∈ segment) :
    ‖deriv (maps r b c i) z‖ ≤ r ∧ (deriv (maps r b c i) z).im = 0 := by
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hz
  have hr := A.pos
  have hb := A.first
  have he : ∀ (i : Letter) d y, Action r b c [i] x y d → 0 ≤ d → d ≤ r →
      ‖deriv (maps r b c i) x‖ ≤ r ∧ (deriv (maps r b c i) x).im = 0 := by
    intro i d y h hd hd'
    change ‖deriv (word (maps r b c) [i]) x‖ ≤ r ∧ (deriv (word (maps r b c) [i]) x).im = 0
    rw [h.derivative.deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
    exact ⟨hd', Complex.ofReal_im _⟩
  cases i with
  | R => exact he _ _ _ (action_R r b c x) hr.le le_rfl
  | G => exact he _ _ _ (action_G r b c x) hr.le le_rfl
  | F =>
    apply he _ _ _ (action_F A hx) (by positivity)
    exact div_le_self hr.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

theorem word_bound (w : List Letter) (hz : z ∈ disk) (hs : z ∈ segment) :
    ‖deriv (word (maps r b c) w) z‖ ≤ r ^ w.length ∧
      (deriv (word (maps r b c) w) z).im = 0 := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    have hd := A.family.append_deriv [i] w hz
    change deriv (word (maps r b c) (i::w)) z =
      deriv (maps r b c i) (word (maps r b c) w z) * deriv (word (maps r b c) w) z at hd
    have h := A.segment_bound i (A.segment_word w hs)
    rw [hd, norm_mul, List.length_cons, pow_succ', Complex.mul_im, ih.2, h.2]
    exact ⟨mul_le_mul h.1 ih.1 (norm_nonneg _) A.pos.le, by ring⟩

theorem real : AllReal disk (maps r b c) :=
  fun w hw _ hz hf => (A.word_bound w hz (A.segment_fixed hw hz hf)).2

theorem peaks (n : ℕ) : multiplierMax disk (maps r b c) n = r^n := by
  have hr := A.pos
  apply le_antisymm
  · obtain ⟨w, hw, p, hp, hf, ht⟩ := A.family.peak_attained n
    rw [← ht, ← hw]
    by_cases h : w = []
    · subst w; simp [word]
    exact (A.word_bound w hp (A.segment_fixed h hp hf)).1
  · apply le_csSup (A.family.compact_values n).bddAbove
    apply A.family.repeat_optimal R
    intro z _
    have h := ((hasDerivAt_id z).const_mul (r:ℂ)).deriv
    simpa [maps, abs_of_pos hr] using congrArg norm h

theorem critical : Critical disk (maps r b c) (-Real.log r) := by
  refine ⟨neg_pos.mpr (Real.log_neg A.pos A.small), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [A.peaks, Real.log_pow]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

end Parameters
end RealMultipliers.Example
