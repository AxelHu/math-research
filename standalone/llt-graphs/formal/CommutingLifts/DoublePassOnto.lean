module
public import CommutingLifts.DoublePassLift

/-!
# Removing the endpoint obstruction without changing the initial class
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

theorem at_top (h : A.III) {m : V} (hm : m ∈ A.neg) (h' : m ∈ range (A.x^R)) :
    ∃ v ∈ A.neg, m = ((A.x*A.y)^R) v := by
  obtain ⟨v,hv,he⟩ := h R (R+1) (by omega) le_rfl m hm (Submodule.mem_sup_left h')
  obtain ⟨u,w,e⟩ := A.box_iff.mp he
  rw [A.xn, A.yn, LinearMap.zero_apply, LinearMap.zero_apply, add_zero] at e
  exact ⟨v, hv, sub_eq_zero.mp e.symm⟩

theorem endpoint [CharZero K] (h : A.III) {m : V} (hm : m ∈ A.neg)
    (h' : m ∈ range (A.x^R)) :
    ∃ w ∈ range (A.y^R), A.gauge w R = m := by
  obtain ⟨v,hv,rfl⟩ := A.at_top h hm h'
  let z := (2:K)⁻¹ • v
  have hz : z ∈ A.neg := A.neg.smul_mem _ hv
  refine ⟨(A.y^R) z, ⟨_,rfl⟩, ?_⟩
  rw [gauge, A.syPow, A.mem_neg.mp hz, map_neg, map_neg, sub_neg_eq_add,
      ← commuteAt ((A.xy.pow_left R).pow_right R), ← map_add, ← map_add, A.xy.mul_pow,
      mul_apply_eq_comp]
  unfold z
  rw [← smul_add, twice]

theorem first_gauge (b : ℕ) {w : V} (hw : w ∈ range (A.y^R)) :
    A.firstMap (fun j => A.gauge w (b+j)) ∈ A.step.box (b+1) (b+1) := by
  let q := (A.step.x^(b+1)) (A.p w 0 0 0)
  have hq : q ∈ range (A.step.x^(b+1)) := ⟨_,rfl⟩
  have hz : q - A.step.s q ∈ A.step.box (b+1) (b+1) :=
    (A.step.box _ _).sub_mem (Submodule.mem_sup_left hq)
      (Submodule.mem_sup_right (A.step.flipped' hq))
  have he : q - A.step.s q = A.firstMap (fun j => A.gauge w (b+j)) := by
    change q - A.step.s q = A.p (A.gauge w (b+1)) (A.gauge w b) (A.gauge w b) 0
    unfold q
    simp only [A.step_xpow, A.step_s, A.p_sub, map_zero, sub_zero, zero_sub, A.sxPow,
      A.p_eq, gauge]
    refine ⟨trivial, ?_, ?_, by simp⟩
    · rw [sub_sub_cancel]
      exact imApply (A.xy.symm.pow_left b) (A.flipped hw)
    · rw [show -((A.y^b) (A.s w)) - ((A.x^b) w - (A.y^b) (A.s w)) = -((A.x^b) w) by abel]
      exact (range _).neg_mem (imApply (A.xy.pow_left b) hw)
  rwa [← he]

theorem reset_lift [CharZero K] {b : ℕ} (hb : b < R) (h : A.III)
    {m : ℕ → V} (hm : m ∈ A.chains b) (ht : m (R-b) ∈ range (A.x^R)) :
    ∃ z ∈ A.stop b, A.firstMap m - A.firstMap z ∈ A.step.box (b+1) (b+1) := by
  obtain ⟨w,hw,he⟩ := A.endpoint h ((A.in_chains.mp hm).alt (R-b)) ht
  let g := fun j => A.gauge w (b+j)
  have hg := A.in_chains.mpr (A.from_gauge b w)
  refine ⟨m-g, ⟨(A.chains b).sub_mem hm hg, ?_⟩, ?_⟩
  · change m (R-b) - A.gauge w (b+(R-b)) = 0
    rw [Nat.add_sub_of_le hb.le, he, sub_self]
  · rw [map_sub, sub_sub_cancel]
    exact A.first_gauge b hw

theorem onto [CharZero K] {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R) (h : A.III)
    {v : ℕ → A.Next} (hv : A.step.Chain (b+1) v) :
    ∃ m ∈ A.stop b, v 0 - A.firstMap m ∈ A.step.box (a+1) (b+1) := by
  obtain rfl | hb := eq_or_lt_of_le hb
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hv.vanish 0 (by omega), map_zero, sub_zero]
    exact zero_mem _
  obtain ⟨w,hw,ht,u,c,d,he⟩ := A.adjust hv
  obtain ⟨m,hm,hs,hv'⟩ := A.reverse_lift hb w hw u c d he
  obtain ⟨z,hz,hz'⟩ := A.reset_lift hb h hm hs
  have hi := (A.step.box _ _).add_mem ((A.step.box _ _).add_mem ht hv') hz'
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at hi
  exact ⟨z,hz,A.step.box_le (by omega) le_rfl hi⟩

end Board

end DoublePass

end
end CommutingLifts
