module
public import CommutingLifts.TiedBlocksStrip

/-!
# The companion of the genuine two-real-position pencil on the alternating space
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

def sigmaOp : End K A.neg := ((A.x + A.y).comp A.neg.subtype).codRestrict A.neg (by
  intro m
  change A.x m.val + A.y m.val ∈ A.neg
  rw [A.mem_neg,map_add,A.sx,A.sy,A.mem_neg.mp m.property]
  simp [add_comm])

def piOp : End K A.neg := ((A.x * A.y).comp A.neg.subtype).codRestrict A.neg (by
  intro m
  change A.x (A.y m.val) ∈ A.neg
  rw [A.mem_neg,A.sx,A.sy,A.mem_neg.mp m.property,commuteAt A.xy.symm,map_neg,map_neg])

def poly : End K (ℕ → A.neg) :=
  v^2 - lift (sigmaOp A) * v + lift (piOp A)

abbrev G := A.neg × A.neg

def t : End K (G A) :=
  (-(piOp A).comp (LinearMap.snd ..)).prod
    (LinearMap.fst .. + (sigmaOp A).comp (LinearMap.snd ..))

def e : A.neg →ₗ[K] G A := LinearMap.inl ..

def eps : G A →ₗ[K] V :=
  A.neg.subtype.comp (LinearMap.fst ..) + (A.y.comp A.neg.subtype).comp (LinearMap.snd ..)

@[simp] theorem eps_def (a : G A) : eps A a = a.1.val + A.y a.2.val := rfl

@[simp] theorem t_left (a : G A) : (t A a).1.val = -A.x (A.y a.2.val) := rfl

@[simp] theorem t_right (a : G A) :
    (t A a).2.val = a.1.val + (A.x a.2.val + A.y a.2.val) := rfl

theorem eps_t (a : G A) : eps A (t A a) = A.y (eps A a) := by
  rw [eps_def,t_left,t_right,eps_def,map_add,map_add,map_add,commuteAt A.xy]
  abel

theorem eps_pow (j : ℕ) (a : G A) : eps A ((t A^j) a) = (A.y^j) (eps A a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',pow_succ' A.y,mul_apply_eq_comp,mul_apply_eq_comp,eps_t,ih]

theorem right_expand (j : ℕ) (a : G A) :
    ((t A^j) a).2.val = A.h j (eps A a) + (A.x^j) a.2.val := by
  induction j with
  | zero => simp [Board.h_zero]
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,t_right,pow_succ' A.x,mul_apply_eq_comp]
    have he := eps_pow A j a
    rw [eps_def] at he
    rw [A.hx,← he]
    simp only [ih,map_add]
    abel

theorem t_r (a : G A) :
    eps A ((t A^(R+1)) a) = 0 ∧ ((t A^(R+1)) a).2.val = A.h (R+1) (eps A a) :=
  ⟨by rw [eps_pow,A.yn,LinearMap.zero_apply], by rw [right_expand,A.xn,LinearMap.zero_apply,add_zero]⟩

theorem zero_iff (a : G A) : a = 0 ↔ eps A a = 0 ∧ a.2.val = 0 := by
  constructor
  · rintro rfl
    exact ⟨map_zero _,rfl⟩
  · rintro ⟨h,k⟩
    rw [eps_def,k,map_zero,add_zero] at h
    exact Prod.ext (Subtype.ext h) (Subtype.ext k)

theorem nil : t A^(R+1+(R+1)) = 0 := by
  apply LinearMap.ext
  intro a
  rw [pow_add,mul_apply_eq_comp, LinearMap.zero_apply, zero_iff]
  exact ⟨(t_r A _).1,by rw [(t_r A _).2,(t_r A a).1,map_zero]⟩

theorem eps_ker (h : A.I) (a : G A) : eps A a = 0 ↔ a ∈ range (t A^(R+1)) := by
  constructor
  · intro ha
    have hc : A.y a.2.val = -a.1.val := by
      rw [eps_def,add_comm,add_eq_zero_iff_eq_neg] at ha
      exact ha
    have hxy : A.x a.2.val = A.y a.2.val := by
      have he := congrArg A.s hc
      rw [A.sy, A.mem_neg.mp a.2.property, map_neg, map_neg, A.mem_neg.mp a.1.property] at he
      exact (neg_inj.mp he).trans hc.symm
    obtain ⟨w,hw,he⟩ := h _ a.2.property hxy
    let z := e A ⟨w,hw⟩
    have hz : eps A z = w := by
      change w + A.y 0 = w
      simp
    refine ⟨z,sub_eq_zero.mp ?_⟩
    rw [zero_iff,map_sub,(t_r A z).1,ha,sub_zero]
    refine ⟨rfl,?_⟩
    change ((t A^(R+1)) z).2.val - a.2.val = 0
    rw [(t_r A z).2,hz,he,sub_self]
  · rintro ⟨z,rfl⟩
    exact (t_r A z).1

end Pair

end TiedBlocks

end
end CommutingLifts
