module
public import CommutingLifts.TiedBlocksDiagonal

/-!
# Exact corner recovery by two divisions at infinity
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

theorem div_skip (x : End K V) (r i : ℕ) (f : ℕ → V) :
    divBy x r (skip (K := K) i f) = skip (K := K) i (divBy x r f) := by
  ext j
  rw [div_apply, skip_apply, div_apply, skip_skip, show j+1+i = j+i+1 by omega]

theorem div_v (x : End K V) (r : ℕ) (f : ℕ → V) :
    divBy x r (v (K := K) f) = v (K := K) (divBy x r f) + headOnly (K := K) (ev x r f) := by
  ext j
  have h (i : ℕ) : skip (K := K) (i+1) (v (K := K) f) = skip (K := K) i f := by
    ext k
    simp [← add_assoc]
  cases j with
  | zero => rw [div_apply,h,skip_zero,Pi.add_apply,v_zero,headOnly_zero,zero_add]
  | succ i => rw [div_apply,h,Pi.add_apply,v_succ,div_apply,headOnly_succ,add_zero]

theorem coeff (b : ℕ) (f : ℕ → V) :
    ev A.y (R+1) (divBy A.x (R+1) ((v (K := K)^b) f)) =
    A.h b (ev A.x (R+1) f) + (A.y^b) (ev A.y (R+1) (divBy A.x (R+1) f)) := by
  induction b with
  | zero => simp [Board.h_zero]
  | succ b ih =>
    rw [pow_succ',mul_apply_eq_comp,div_v,map_add,ev_shift A.yn,ev_head A.yn,ih,map_add,
      ev_pow A.xn,A.hy,pow_succ' A.y,mul_apply_eq_comp]
    abel

def readT (s b : ℕ) : (ℕ → A.neg) →ₗ[K] V :=
  (ev A.y (R+1)).comp ((divBy A.x (R+1)).comp
    ((skip s).comp ((v^b).comp (lift A.neg.subtype))))

def remnant (s a b : ℕ) : Dom A →ₗ[K] (V ⧸ A.box a b) :=
  (A.box a b).mkQ.comp
    ((A.neg.subtype.comp (LinearMap.proj (s-1))).comp (LinearMap.fst ..)
      - (readT A s b).comp (LinearMap.snd ..))

theorem remnant_def (s a b : ℕ) (m z : ℕ → A.neg) :
    remnant A s a b (m,z) = (A.box a b).mkQ ((m (s-1)).val - readT A s b z) := rfl

theorem delta_swap (f : ℕ → V) : delta A.y (delta A.x f) = delta A.x (delta A.y f) := by
  have h : lift A.x (lift A.y f) = lift A.y (lift A.x f) := funext fun _ => commuteAt A.xy _
  simp only [delta,LinearMap.sub_apply,map_sub,lift_v,h]
  abel

theorem recover {s b : ℕ} (hs : 0 < s) (m z : ℕ → A.neg)
    (h : poly A m = (v (K := K)^b) z) :
    readT A s b z = (m (s-1)).val := by
  have h' := factor A m
  rw [h,lift_pow,delta_swap] at h'
  rw [readT,comp_apply,comp_apply,comp_apply,comp_apply,h',div_skip,div_delta A.xn]
  have hs' : s = (s-1)+1 := by omega
  conv => lhs; rw [hs']
  rw [← div_apply,div_delta A.yn,lift_apply]
  rfl

theorem shifted (s a b : ℕ) (w : ℕ → A.neg) :
    (A.box a b).mkQ (readT A s b ((v (K := K)^s) w)) = theta A a b w := by
  rw [readT,comp_apply,comp_apply,comp_apply,comp_apply,lift_pow,
    commuteAt (Commute.pow_pow_self (v (K := K) (V := V)) b s) (lift A.neg.subtype w),skip_shift,coeff, map_add,
    show (A.box a b).mkQ ((A.y^b) _) = 0 by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_right ⟨_,rfl⟩,add_zero]
  rfl

theorem remainder {s b : ℕ} (hs : 0 < s) (a : ℕ) (m z f w : ℕ → A.neg)
    (h : poly A (m - (v (K := K)^s) f) =
      (v (K := K)^b) (z + (v (K := K)^s) w)) :
    remnant A s a b (m,z) = theta A a b w := by
  have he := recover A hs _ _ h
  rw [map_add,Pi.sub_apply,v_low s f (by omega : s-1 < s),sub_zero] at he
  rw [remnant_def, ← he,add_sub_cancel_left,shifted]

end Pair

end TiedBlocks

end
end CommutingLifts
