module
public import CommutingLifts.DoublePassStep

/-!
# The simultaneous-image criterion and both power formulas
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Board

theorem step_x (a b c d : V) :
    A.step.x (A.p a b c d) = A.p (A.x a) a (A.x c) c := A.newX_p ..

theorem step_y (a b c d : V) :
    A.step.y (A.p a b c d) = A.p (A.y a) (A.y b) a b := A.newY_p ..

theorem step_s (a b c d : V) :
    A.step.s (A.p a b c d) = A.p (A.s a) (A.s c) (A.s b) d := A.newS_p ..

theorem step_xpow (i : ℕ) (a b c d : V) :
    (A.step.x^(i+1)) (A.p a b c d) =
    A.p ((A.x^(i+1)) a) ((A.x^i) a) ((A.x^(i+1)) c) ((A.x^i) c) := A.newX_pow ..

theorem step_ypow (i : ℕ) (a b c d : V) :
    (A.step.y^(i+1)) (A.p a b c d) =
    A.p ((A.y^(i+1)) a) ((A.y^(i+1)) b) ((A.y^i) a) ((A.y^i) b) := by
  induction i with
  | zero => simp [step_y]
  | succ i ih =>
    rw [pow_succ' A.step.y, mul_apply_eq_comp, ih, A.step_y,
      pow_succ' A.y (i+1), mul_apply_eq_comp, mul_apply_eq_comp]

theorem step_xy_pow (i : ℕ) (a b c d : V) :
    ((A.step.x * A.step.y)^(i+1)) (A.p a b c d) =
    let v := ((A.x * A.y)^i) a
    A.p (A.x (A.y v)) (A.y v) (A.x v) v := by
  induction i generalizing a b c d with
  | zero => simp [step_x, step_y, mul_apply_eq_comp]
  | succ i ih =>
    rw [pow_succ (A.step.x * A.step.y), mul_apply_eq_comp, mul_apply_eq_comp, A.step_y,
      A.step_x, ih, pow_succ (A.x * A.y) i]
    rfl

/-- A criterion for the simultaneous image. The last coordinate is zero.
There is no need for the first three to be alternating. -/
theorem membership {a b : ℕ} (ha : a ≤ R) (hb : b ≤ R) (n m l : V) :
    A.p n m l 0 ∈ A.step.box (a+1) (b+1) ↔
    ∃ z ∈ A.neg, z ∈ A.box a b ∧ n = A.x m + A.y l - A.x (A.y z) ∧
      m - A.y z ∈ range (A.x^a) ∧ l - A.x z ∈ range (A.y^b) := by
  rw [A.step.box_iff]
  constructor
  · rintro ⟨p, q, h⟩
    obtain ⟨u, _, w, _, rfl⟩ := A.p_surj p
    obtain ⟨v, t, _, _, rfl⟩ := A.p_surj q
    rw [A.step_xpow, A.step_ypow, A.p_add, A.p_eq, sub_zero] at h
    obtain ⟨hn, hm, hl, hz⟩ := h
    obtain ⟨z, hz, k, hk, hzk⟩ := Submodule.mem_sup.mp hz
    simp only [pow_succ' A.x a, pow_succ' A.y b, mul_apply_eq_comp] at hn hm hl
    have uz : z = (A.x^a) w + (A.y^b) t - k := eq_sub_of_add_eq hzk
    refine ⟨z, hz, ?_, ?_, ?_, ?_⟩
    · rw [uz]
      exact (A.box a b).sub_mem (A.box_iff.mpr ⟨w, t, rfl⟩) (A.box_le ha hb hk)
    · have km := A.x_kill hm
      have kl := A.y_kill hl
      rw [map_sub, map_add, sub_eq_zero] at km kl
      rw [← hn, ← km, ← kl, uz, map_sub, map_add, map_sub, map_add, A.x_kill (A.y_box hk),
        commuteAt A.xy ((A.x^a) w)]
      abel
    · rw [uz, map_sub, map_add]
      have e : m - (A.y ((A.x^a) w) + A.y ((A.y^b) t) - A.y k) =
          (A.x^a) u - ((A.x^a) u + A.y ((A.y^b) t) - m) -
          A.y ((A.x^a) w) + A.y k := by abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ⟨_,rfl⟩ (imLower ha hm))
        (imApply A.xy.symm ⟨_,rfl⟩)) (imLower ha (A.y_box hk))
    · rw [uz, map_sub, map_add]
      have e : l - (A.x ((A.x^a) w) + A.x ((A.y^b) t) - A.x k) =
          (A.y^b) v - (A.x ((A.x^a) w) + (A.y^b) v - l) -
          A.x ((A.y^b) t) + A.x k := by abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ⟨_,rfl⟩ (imLower hb hl))
        (imApply A.xy ⟨_,rfl⟩)) (imLower hb (A.x_box hk))
  · rintro ⟨z, hz, he, hn, ⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨w, t, rfl⟩ := A.box_iff.mp he
    refine ⟨A.p (u + A.y w) 0 w 0, A.p (v + A.x t) t 0 0, ?_⟩
    rw [A.step_xpow, A.step_ypow, A.p_add, A.p_eq, sub_zero, pow_succ' A.x, pow_succ' A.y]
    simp only [mul_apply_eq_comp, map_add, commuteAt (A.xy.pow_left a),
      commuteAt (A.xy.symm.pow_left b), hu, hv, hn]
    refine ⟨?_, ?_, ?_, A.negLose hz⟩
    · simp only [map_add, map_sub, commuteAt A.xy]
      abel
    · convert (range (A.x^R)).zero_mem using 1
      abel
    · convert (range (A.y^R)).zero_mem using 1
      abel

end Board

end DoublePass

end
end CommutingLifts
