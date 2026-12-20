import PlaneGap.Conditional

/-! Under the law conditional on the event, its reciprocal posterior is a
supermartingale. The inequality accounts for cells on which the event disappears. -/

noncomputable section

namespace PlaneGap

open Finset Real

namespace Law

variable {A B : Type*} [Fintype A] [DecidableEq B] (P : Law A)
  (E : A → Bool) (F : View A B)

theorem cell_inverse (i : ℕ) (w : A → ℝ) (hw : F.reads i w) (b : B) :
    (∑ a with F.obs i a = b, P.weight E a * (w a * P.inverse E F i a)) =
      ∑ a with F.obs i a = b,
        if P.hits E F i (F.obs i a) = 0 then 0 else P.p a * w a := by
  by_cases hempty : (univ.filter fun a => F.obs i a = b) = ∅
  · rw [hempty, sum_empty, sum_empty]
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hempty
  have ha' := (mem_filter.mp ha).2
  have hleft :
      (∑ z with F.obs i z = b, P.weight E z * (w z * P.inverse E F i z)) =
        P.hits E F i b * (w a * P.ratio E F i b) := by
    rw [hits, sum_mul]
    apply sum_congr rfl
    intro z hz
    have hz' := (mem_filter.mp hz).2
    rw [inverse, hw (hz'.trans ha'.symm), hz']
  rw [hleft]
  by_cases hzero : P.hits E F i b = 0
  · rw [hzero, zero_mul]
    symm
    apply sum_eq_zero
    intro z hz
    rw [(mem_filter.mp hz).2, if_pos hzero]
  · calc
      _ = P.cell F i b * w a := by
        rw [ratio, if_neg hzero]
        field_simp
      _ = _ := by
        rw [cell, sum_mul]
        apply sum_congr rfl
        intro z hz
        have hz' := (mem_filter.mp hz).2
        rw [hz', if_neg hzero, hw (hz'.trans ha'.symm)]

variable [Fintype B]

theorem avg_inverse (h : 0 < P.mass E) (i : ℕ) (w : A → ℝ) (hw : F.reads i w) :
    (P.given E h).avg (fun a => w a * P.inverse E F i a) =
      (∑ a, if P.hits E F i (F.obs i a) = 0 then 0 else P.p a * w a) / P.mass E := by
  rw [given_avg]
  congr 1
  rw [← sum_fiberwise univ (F.obs i) (fun a => P.weight E a * (w a * P.inverse E F i a)),
      ← sum_fiberwise univ (F.obs i) (fun a =>
        if P.hits E F i (F.obs i a) = 0 then 0 else P.p a * w a)]
  exact sum_congr rfl (fun b _ => P.cell_inverse E F i w hw b)

theorem inverse_super (h : 0 < P.mass E) : Super (P.given E h) F (P.inverse E F) where
  visible i := fun hab => congrArg (P.ratio E F i) hab
  test := by
    intro i j hij w hw hn
    simp_rw [mul_sub]
    rw [avg_sub, sub_nonpos, P.avg_inverse E F h j w (View.reads.later hw hij),
        P.avg_inverse E F h i w hw]
    apply div_le_div_of_nonneg_right _ h.le
    apply sum_le_sum
    intro a _
    by_cases hi : P.hits E F i (F.obs i a) = 0
    · have hj := le_antisymm ((P.hits_anti E F hij a).trans hi.le) (P.hits_nonneg E F _ _)
      rw [if_pos hi, if_pos hj]
    · rw [if_neg hi]
      split
      · exact mul_nonneg (P.nonneg a) (hn a)
      · exact le_rfl

end Law

end PlaneGap
