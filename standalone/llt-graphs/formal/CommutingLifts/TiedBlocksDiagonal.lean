module
public import CommutingLifts.TiedBlocksProjection

/-!
# The old alternating diagonal as a companion kernel
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TiedBlocks

open scoped Classical

open Module LinearMap
open DoublePass

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Pair

def eta : (ℕ → A.neg) →ₗ[K] V :=
  (A.h (R+1)).comp ((ev A.x (R+1)).comp (lift A.neg.subtype))

def theta (a b : ℕ) : (ℕ → A.neg) →ₗ[K] (V ⧸ A.box a b) :=
  (A.box a b).mkQ.comp ((A.h b).comp ((ev A.x (R+1)).comp (lift A.neg.subtype)))

def N := A.neg.map (A.h (R+1))

def PureN : Prop := ∀ i ≤ R+1, ∀ m ∈ N A, m ∈ range (A.x^i) → ∃ n ∈ N A, (A.x^i) n = m

theorem alternates (q : ℕ → A.neg) : eta A q = A.h (R+1) (eps A (g A q)) := by
  have hh (z : V) : A.h (R+1) (A.y z) = A.x (A.h (R+1) z) := by
    rw [A.hy', A.hdiff]
  rw [eta,comp_apply,comp_apply,eps_g,ev_inter A.y _ hh,ev_inter A.x _ (A.hx' _)]

theorem nil_iff (q : ℕ → A.neg) : (t A^(R+1)) (g A q) = 0 ↔ eta A q = 0 := by
  rw [zero_iff,(t_r A _).1,(t_r A _).2,alternates,eq_self_iff_true,true_and]

theorem eta_value (q : ℕ → A.neg) : A.x (eta A q) = A.y (eta A q) := A.hdiff _

theorem eta_pow (i : ℕ) (q : ℕ → A.neg) :
    eta A ((v (K := K)^i) q) = (A.x^i) (eta A q) := by
  rw [eta,comp_apply,comp_apply,comp_apply,comp_apply,lift_pow,ev_pow A.xn]
  exact commuteAt ((show Commute (A.h (R+1)) A.x from LinearMap.ext (A.hx' (R+1))).pow_right i) _

theorem theta_kill (a b : ℕ) (q : ℕ → A.neg) : theta A a b ((v (K := K)^a) q) = 0 := by
  rw [theta,comp_apply,comp_apply,comp_apply,lift_pow,ev_pow A.xn,
    commuteAt ((show Commute (A.h b) A.x from LinearMap.ext (A.hx' b)).pow_right a),
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left ⟨_,rfl⟩

theorem eta_range (h : A.I) : range (eta A) = N A := by
  ext m
  constructor
  · rintro ⟨q,rfl⟩
    have hh : eta A q ∈ A.neg := by
      rw [alternates,← (t_r A (g A q)).2]
      exact ((t A^(R+1)) (g A q)).2.property
    exact h _ hh (eta_value A q)
  · rintro ⟨w,hw,rfl⟩
    refine ⟨headOnly (K := K) ⟨w,hw⟩,?_⟩
    rw [alternates,g_head]
    change A.h (R+1) (w + A.y 0) = _
    simp

theorem h_add (b i : ℕ) (m : V) :
    A.h (b+i) m = (A.y^i) (A.h b m) + (A.x^b) (A.h i m) := by
  induction i with
  | zero => simp [Board.h_zero]
  | succ i ih =>
    rw [← add_assoc,A.hy, ih, A.hy i, pow_succ', pow_add, mul_apply_eq_comp,
      mul_apply_eq_comp, map_add, map_add, commuteAt (A.xy.symm.pow_right b), add_assoc]

theorem theta_n (h : A.I) (hp : PureN A) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R+1)
    {q : ℕ → A.neg} (hq : theta A a b q = 0) :
    ∃ w, eta A q = (A.x^a) (eta A w) := by
  let m := ev A.x (R+1) (lift A.neg.subtype q)
  rw [theta,comp_apply,comp_apply,comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨u,z,hz⟩ := A.box_iff.mp hq
  have he : eta A q ∈ range (A.x^a) := by
    change A.h (R+1) m ∈ _
    let i := R+1-b
    have hi : b+i = R+1 := by unfold i; omega
    rw [← hi,h_add,show A.h b m = _ from hz.symm,map_add,
      show (A.y^i) ((A.y^b) z) = 0 by
        rw [← mul_apply_eq_comp,← pow_add,add_comm i b,hi,A.yn,LinearMap.zero_apply],add_zero]
    exact (range (A.x^a)).add_mem
      (imApply (A.xy.symm.pow_left i) (show (A.x^a) u ∈ _ from ⟨u,rfl⟩))
      (imLower hab ⟨_,rfl⟩)
  have hm : eta A q ∈ N A := by rw [← eta_range A h]; exact ⟨q,rfl⟩
  obtain ⟨w,hw,he⟩ := hp a (hab.trans hb) _ hm he
  rw [← eta_range A h] at hw
  obtain ⟨w,rfl⟩ := hw
  exact ⟨w,he.symm⟩

end Pair

end TiedBlocks

end
end CommutingLifts
