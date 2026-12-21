import IrregularPins.SharpProfiles.Bounded
import IrregularPins.SharpProfiles.Bend

/-! The flat tail and the anticipation subtraction are both accounted for at the ticket level. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {d h q t m v c a b : ℝ}

theorem Bend.envelope (W : Bend d h q t m v) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    L (ramp m t) q c b = min (q*(b-c)) (ramp m t b-ramp m t c) := by
  refine le_antisymm
    (le_min (L_quota W.profile q hc hcb hb) (L_value W.profile q hc hcb hb))
    (L_lower W.profile hc hcb hb ?_)
  intro u hu
  rcases le_total (m*u) t with h|h
  · apply le_trans (min_le_left _ _)
    rw [show ramp m t u = m*u from min_eq_left h]
    have hl : ramp m t c ≤ m*c := min_le_left _ _
    linarith only [hl,mul_le_mul_of_nonneg_right W.mq (sub_nonneg.mpr hu.1)]
  · apply le_trans (min_le_right _ _)
    rw [show ramp m t u = t from min_eq_right h]
    have hl : ramp m t b ≤ t := min_le_right _ _
    linarith only [hl,mul_nonneg W.params.pos.le (sub_nonneg.mpr hu.2)]

theorem Bend.maximum (W : Bend d h q t m v) (hc : 0 ≤ c) (hcb : c ≤ b) (hb : b ≤ 1) :
    M (ramp m t) h q c b = min (q*(b-c)) (ramp m t b - ramp m t c) := by
  have hn := sub_nonneg.mpr (W.profile.mono ⟨hc,hcb.trans hb⟩ ⟨hc.trans hcb,hb⟩ hcb)
  rw [M,W.envelope hc hcb hb]
  refine max_eq_left (max_le (le_min ?_ ?_) (le_min ?_ ?_))
  · have h := mul_le_mul_of_nonneg_left (W.capped hcb) W.params.alpha_pos.le
    rwa [← mul_assoc,W.slope] at h
  · exact mul_le_of_le_one_left hn W.params.alpha_lt.le
  · linarith only [W.capped hcb,mul_le_mul_of_nonneg_right W.upper (sub_nonneg.mpr hcb)]
  · exact sub_le_self _ (sub_nonneg.mpr hcb)

def stopped (q v x : ℝ) := q * min x v

theorem stopped_mono (v : ℝ) (hq : 0 ≤ q) : Monotone (stopped q v) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (min_le_min h le_rfl) hq

theorem stopped_slope (v : ℝ) (hq : 0 ≤ q) (hca : c ≤ a) :
    stopped q v a - stopped q v c ≤ q*(a-c) := by
  rw [stopped,stopped,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hq
  rcases le_total c v with h|h
  · rw [min_eq_left h]
    exact sub_le_sub (min_le_left _ _) le_rfl
  · rw [min_eq_right h,min_eq_right (h.trans hca),sub_self]
    exact sub_nonneg.mpr hca

/-- Beyond v the room condition forces c far enough to the right.
The same potential also handles c at or beyond v. -/
theorem Bend.stop_bound (W : Bend d h q t m v) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hb : b ≤ 1) (hr : 2*b ≤ 1+c) :
    M (ramp m t) h q c b ≤ stopped q v b - stopped q v c := by
  rw [W.maximum hc hcb hb]
  rcases le_total b v with h|h
  · rw [stopped,stopped,min_eq_left h,min_eq_left (hcb.trans h),← mul_sub]
    exact min_le_left _ _
  apply le_trans (min_le_right _ _)
  rw [W.flat h]
  rcases le_total (m*c) t with hf|hf
  · have he : t-m*c ≤ q*(v-c) := by
      linarith only [W.balance,mul_nonneg (sub_nonneg.mpr W.mq)
        (show 0 ≤ 1+c-2*v by linarith only [hr,h])]
    rw [ramp,min_eq_left hf,stopped,stopped,min_eq_right h,← mul_sub]
    exact he.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl (min_le_left _ _)) W.params.pos.le)
  · rw [ramp,min_eq_right hf,sub_self]
    exact sub_nonneg.mpr (stopped_mono _ W.params.pos.le hcb)

theorem Bend.ticket (W : Bend d h q t m v) (z : Ticket) (H : Valid 1 z) :
    price (ramp m t) d h q z ≤ stopped q v z.b - stopped q v z.a := by
  have hab := H.length.le
  have hp := W.params.pos.le
  have h₁ := W.stop_bound H.left (H.anchor.trans hab) H.right H.room
  have h₂ := M_anchor W.params W.profile H.left H.anchor H.stop
  rw [W.maximum H.left H.anchor H.stop] at h₂
  have h₃ := stopped_slope v hp H.anchor
  unfold price
  by_cases he : stopped q v z.a - stopped q v z.c ≤ ramp m t z.a-ramp m t z.c
  · linarith only [h₁,(le_min h₃ he).trans h₂]
  · have ha : t ≤ m*z.a := by
      by_contra! hh
      apply he
      rw [show ramp m t z.a = m*z.a from min_eq_left hh.le]
      have hf : ramp m t z.c ≤ m*z.c := min_le_left _ _
      linarith only [h₃,hf,mul_le_mul_of_nonneg_right W.mq (sub_nonneg.mpr H.anchor)]
    have h₄ : ramp m t z.b ≤ ramp m t z.a := by
      rw [show ramp m t z.a = t from min_eq_right ha]
      exact min_le_right _ _
    rw [min_eq_right ((not_le.mp he).le.trans h₃)] at h₂
    rw [W.maximum H.left (H.anchor.trans hab) H.right]
    have hf := min_le_right (q*(z.b-z.c)) (ramp m t z.b-ramp m t z.c)
    linarith only [h₂,h₄,hf,stopped_mono v hp hab]

theorem Bend.upper_score (W : Bend d h q t m v) :
    T (ramp m t) d h q ≤ firstTerm h q t := by
  apply (T_upper _ _ (stopped_mono _ W.params.pos.le) W.ticket).trans_eq
  rw [stopped,stopped,min_eq_right W.right,min_eq_left W.left,mul_zero,sub_zero,W.target]

end SharpProfiles
