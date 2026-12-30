module
public import CommutingLifts.TiedBlocksCorner

/-!
# Reducing all relations to a common exact identity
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

theorem normal (h : A.I) (hp : Pure A) {b : ℕ} (hb : b ≤ R+1) (l : ℕ)
    {m z : ℕ → A.neg} (u : bands A b l (m,z) = 0) :
    ∃ f w, poly A (m - (v (K := K)^l) f) = (v (K := K)^b) (z + (v (K := K)^l) w) := by
  rw [test A h hp hb, Pencil.pack_zero] at u
  obtain ⟨q,hq,he⟩ := u
  obtain ⟨f,w,rfl⟩ := (pencil A).mem_lat.mp hq
  rw [Pencil.joint_def, map_add, ← Pencil.pp,
    commuteAt (Commute.pow_pow_self (v (K := K) (V := A.neg)) l b) w] at he
  change poly A ((v (K := K)^l) f) + (v (K := K)^b) ((v (K := K)^l) w) =
    poly A m - (v (K := K)^b) z at he
  refine ⟨f,w,?_⟩
  rw [map_sub,map_add,← sub_add_cancel (poly A m) ((v (K := K)^b) z),← he]
  abel

theorem exact_bands (h : A.I) (hp : Pure A) {b : ℕ} (hb : b ≤ R+1) (l : ℕ)
    {m z : ℕ → A.neg} (u : poly A m = (v (K := K)^b) z) : bands A b l (m,z) = 0 := by
  rw [test A h hp hb, Pencil.joint_def,show (pencil A).p m = _ from u,sub_self,map_zero]

theorem shift_bands (h : A.I) (hp : Pure A) {b : ℕ} (hb : b ≤ R+1) (l : ℕ)
    (w : ℕ → A.neg) : bands A b l (0,(v (K := K)^l) w) = 0 := by
  rw [test A h hp hb, Pencil.joint_def, map_zero,zero_sub,Pencil.pack_zero]
  refine ⟨(v (K := K)^b) (-w), (pencil A).mem_lat.mpr ⟨0,-w,by simp⟩, ?_⟩
  rw [commuteAt (Commute.pow_pow_self (v (K := K) (V := A.neg)) l b) (-w),map_neg,map_neg]

def trial (s a b : ℕ) : Dom A →ₗ[K] Outside A b s × (V ⧸ A.box a b) :=
  (bands A b s).prod (remnant A s a b)

theorem trial_zero (s a b : ℕ) (u : Dom A) :
    trial A s a b u = 0 ↔ bands A b s u = 0 ∧ remnant A s a b u = 0 := by
  rw [Prod.ext_iff]
  rfl

theorem trial_exact (h : A.I) (hp : Pure A) {b s : ℕ} (hb : b ≤ R+1) (hs : 0 < s) (a : ℕ)
    {m z : ℕ → A.neg} (u : poly A m = (v (K := K)^b) z) : trial A s a b (m,z) = 0 := by
  rw [trial_zero, remnant_def, recover A hs _ _ u,sub_self,map_zero]
  exact ⟨exact_bands A h hp hb _ u, rfl⟩

theorem trial_shift (h : A.I) (hp : Pure A) {b : ℕ} (hb : b ≤ R+1) (s a : ℕ)
    (w : ℕ → A.neg) : trial A s a b (0,(v (K := K)^(s+a)) w) = 0 := by
  rw [trial_zero, pow_add, mul_apply_eq_comp,remnant_def]
  refine ⟨shift_bands A h hp hb s _,?_⟩
  change (A.box a b).mkQ (0 - _) = 0
  rw [zero_sub,map_neg,shifted,theta_kill,neg_zero]

end Pair

end TiedBlocks

end
end CommutingLifts
