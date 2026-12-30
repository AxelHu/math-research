module
public import CommutingLifts.DoublePassJoint

/-!
# Propagation of the symmetric mixed-power preimage property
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

def bound (i k : ℕ) : Submodule K V :=
  ker (A.x^i) ⊔ ker (A.y^i) ⊔ A.box k k

theorem off (i k : ℕ) (b c d : V) : A.p 0 b c d ∈ A.step.bound (i+1) k := by
  refine Submodule.mem_sup_left (Submodule.mem_sup.mpr
    ⟨A.p 0 b 0 d, ?_, A.p 0 0 c 0, ?_, by simp [A.p_add]⟩)
  · simp [mem_ker, A.step_xpow]
  · simp [mem_ker, A.step_ypow]

theorem lift_bound {i k : ℕ} {a : V} (ha : a ∈ A.bound i k) (b c d : V) :
    A.p a b c d ∈ A.step.bound (i+1) k := by
  obtain ⟨_,hleft,_,hv,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨u,hu,v,hv',rfl⟩ := Submodule.mem_sup.mp hleft
  obtain ⟨z,t,rfl⟩ := A.box_iff.mp hv
  obtain _ | k := k
  · refine Submodule.mem_sup_right (A.step.box_iff.mpr ⟨A.p (u+v+((A.x^0) z + (A.y^0) t)) b c d, 0, ?_⟩)
    simp
  have h1 : A.p (u+v) 0 0 0 ∈ A.step.bound (i+1) (k+1) := by
    refine Submodule.mem_sup_left (Submodule.mem_sup.mpr
      ⟨A.p u 0 0 0, ?_, A.p v 0 0 0, ?_, by simp [A.p_add]⟩)
    · rw [mem_ker, A.step_xpow, pow_succ' A.x, mul_apply_eq_comp, mem_ker.mp hu]
      simp
    · rw [mem_ker, A.step_ypow, pow_succ' A.y, mul_apply_eq_comp, mem_ker.mp hv']
      simp
  have h2 : (A.step.x^(k+1)) (A.p z 0 0 0) + (A.step.y^(k+1)) (A.p t 0 0 0) ∈
      A.step.bound (i+1) (k+1) :=
    Submodule.mem_sup_right (A.step.box_iff.mpr ⟨_, _, rfl⟩)
  have h := (A.step.bound _ _).add_mem ((A.step.bound _ _).add_mem h1 h2)
    (A.off i (k+1) (b-(A.x^k) z) (c-(A.y^k) t) d)
  simpa only [A.step_xpow, A.step_ypow, A.p_add, map_zero, add_zero, zero_add,
    add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right] using h

theorem stepII [CharZero K] (h : A.II) : A.step.II := by
  intro i j hij hj m hs hm
  cases i with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, Nat.sub_zero] at hm ⊢
    exact Submodule.mem_sup_right hm
  | succ i =>
    obtain _ | j := j
    · omega
    obtain ⟨a,b,c,d,rfl⟩ := A.p_surj m
    rw [A.step_s, A.p_eq] at hs
    rw [A.step_xy_pow] at hm
    obtain ⟨p,q,hpq⟩ := A.step.box_iff.mp hm
    obtain ⟨u, _, w, _, rfl⟩ := A.p_surj p
    obtain ⟨v, t, _, _, rfl⟩ := A.p_surj q
    rw [A.step_xpow, A.step_ypow, A.p_add, A.p_eq] at hpq
    have hm' := hpq.2.2.2
    have z : ((A.x*A.y)^i) a ∈ A.box j j := by
      apply A.symBox (by rw [A.sxy, hs.1])
      have hin : A.lose ≤ A.neg ⊔ A.box j j :=
        sup_le_sup le_rfl (A.box_le (by omega) (by omega))
      have he := (A.neg ⊔ A.box j j).sub_mem
        (Submodule.mem_sup_right (A.box_iff.mpr ⟨w,t,rfl⟩)) (hin hm')
      rwa [sub_sub_cancel] at he
    rw [Nat.succ_sub_succ_eq_sub]
    exact A.lift_bound (h i j (by omega) (by omega) a hs.1 z) b c d

end Board

end DoublePass

end
end CommutingLifts
