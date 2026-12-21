import BooleanLayers.Optimum

/-! The positive-part formula for the split problem and the different
answer obtained after the acceptance flag has been discarded. -/

noncomputable section
namespace BooleanLayers.Table

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι) {P : ℝ} {x : ι → ℝ} {a : ι}

theorem split_positive (hp : 0 < P) (hx : T.Feasible P x) :
    T.splitTV P x = ∑ i, x i * max (1/P - T.w i) 0 := by
  have e (i : ι) : x i * max (1/P - T.w i) 0 =
      x i * (1/P) - x i * min (1/P) (T.w i) := by
    rcases le_total (1/P) (T.w i) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left h,mul_zero,sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h),min_eq_right h,mul_sub]
  rw [T.split_overlap hp hx]
  simp only [e,sum_sub_distrib]
  rw [← sum_mul,hx.total,mul_one_div,div_self hp.ne']
  rfl

theorem risk_positive (hp : 0 < P) (hu : P ≤ 1) :
    T.risk P = ∑ i, T.fill P i * max (1/P - T.w i) 0 := by
  rw [T.risk_split hp hu]
  exact T.split_positive hp (T.feasible_fill hp hu)

def accepted (a : ι) (i : ι) := T.p i * (T.w i/T.w a)

theorem accept_feasible (hmax : ∀ i, T.p i ≤ T.p a) :
    T.Feasible (1/T.w a) (T.accepted a) := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · exact (mul_pos (T.pos i) (div_pos (T.positive i) (T.positive a))).le
  · exact mul_le_of_le_one_right (T.pos i).le
      ((div_le_one (T.positive a)).mpr ((T.rank i a).mpr (hmax i)))
  · simp only [accepted,div_eq_mul_inv,← mul_assoc,← sum_mul,T.total]

theorem forget_acceptance (a i : ι) :
    T.accepted a i / (1/T.w a) = T.p i * T.w i := by
  have hw := T.positive a
  unfold accepted
  field_simp

end BooleanLayers.Table
