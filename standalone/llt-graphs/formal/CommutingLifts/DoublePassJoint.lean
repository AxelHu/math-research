module
public import CommutingLifts.DoublePassExtend

/-!
# Propagation of the alternating two-image intersection property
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

theorem joint_at {m : V} (hm : m ∈ A.neg) (i : ℕ) :
    ((A.x*A.y)^i) m ∈ A.neg := by
  rw [A.mem_neg, A.sxy, A.mem_neg.mp hm, map_neg]

theorem stepIII [CharZero K] (h : A.III) : A.step.III := by
  intro i j hij hj q hq hmem
  cases i with
  | zero => exact ⟨q, hq, by simp⟩
  | succ i =>
    obtain _ | j := j
    · omega
    obtain ⟨n,hn,m,rfl⟩ := A.alt_rep hq
    obtain ⟨z,hz,he,heq,_,hl⟩ :=
      (A.membership (a := i) (b := j) (by omega) (by omega) _ _ _).mp hmem
    obtain ⟨w,hw,hw'⟩ := h i j (by omega) (by omega) _ hz he
    let t := ((A.x*A.y)^i) w
    have ht : t ∈ A.neg := A.joint_at hw i
    have hf := A.flipped hl
    rw [map_sub, map_neg, A.ss, A.sx, A.mem_neg.mp hz, map_neg, neg_sub_neg] at hf
    refine ⟨A.p w 0 0 0, ?_, ?_⟩
    · rw [A.step.mem_neg, A.step_s, A.p_neg, A.mem_neg.mp hw, map_zero, neg_zero]
    · rw [A.step_xy_pow, A.p_sub]
      have hp : A.p (n - A.x (A.y t)) (m - A.y t) (-A.s m - A.x t) (0 - t) =
          A.p (n - A.x (A.y t)) (m - A.y t) (-A.s m - A.x t) 0 := by
        apply (A.p_eq ..).mpr
        refine ⟨rfl, by simp, by simp, ?_⟩
        rw [zero_sub, sub_zero]
        exact A.negLose (A.neg.neg_mem ht)
      rw [hp]
      refine (A.membership (a := j) (b := j) (by omega) (by omega) _ _ _).mpr
        ⟨z-t, A.neg.sub_mem hz ht, hw', ?_, ?_, ?_⟩
      · simp only [heq, map_sub, commuteAt A.xy]
        abel
      · rw [map_sub, sub_sub_sub_cancel_right]
        exact (range _).neg_mem_iff.mp (by rwa [neg_sub])
      · rw [map_sub, sub_sub_sub_cancel_right]
        exact hl

end Board

end DoublePass

end
end CommutingLifts
