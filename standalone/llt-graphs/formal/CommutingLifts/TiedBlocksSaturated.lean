module
public import CommutingLifts.TiedBlocksNormal

/-!
# All alternating diagonal images are truncations of one companion submodule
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

def part (a b : ℕ) : (ℕ → A.neg) →ₗ[K] (G A ⧸ range (t A^(b+a))) :=
  (range (t A^(b+a))).mkQ.comp ((t A^b).comp (g A))

theorem part_eq (a b : ℕ) (z : ℕ → A.neg) :
    part A a b z = 0 ↔ ∃ m w, poly A m =
      (v (K := K)^b) (z + (v (K := K)^a) w) := by
  rw [part,comp_apply,comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have he (i : ℕ) (q : ℕ → A.neg) :
      g A ((v (K := K)^i) q) = (t A^i) (g A q) := (pencil A).gp i q
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨w,rfl⟩ := surj A u
    have hf : g A ((v (K := K)^b) (z + (v (K := K)^a) (-w))) = 0 := by
      rw [he,map_add,map_neg,map_neg,he,map_add,map_neg,← mul_apply_eq_comp (t A^b) (t A^a),
        ← pow_add,hu,add_neg_cancel]
    obtain ⟨m,hm⟩ := (g_exact A _).mp hf
    exact ⟨m,-w,hm⟩
  · rintro ⟨m,w,hm⟩
    have hf := (g_exact A _).mpr ⟨m,hm⟩
    rw [he,map_add,he,map_add, ← mul_apply_eq_comp (t A^b) (t A^a),← pow_add,
      add_eq_zero_iff_eq_neg] at hf
    exact ⟨-g A w, by rw [map_neg,← hf]⟩

theorem no_corner (h : A.I) (hp : Pure A) {b : ℕ} (hb : b ≤ R+1) (l : ℕ)
    (z : ℕ → A.neg) : (∃ m, bands A b l (m,z) = 0) ↔ part A l b z = 0 := by
  rw [part_eq]
  constructor
  · rintro ⟨m,u⟩
    obtain ⟨f,w,hw⟩ := normal A h hp hb l u
    exact ⟨_,w,hw⟩
  · rintro ⟨m,w,hw⟩
    have e := exact_bands A h hp hb l hw
    rw [show (m,z + (v (K := K)^l) w) =
        (m,z) + ((0 : ℕ → A.neg),(v (K := K)^l) w) by simp,
      map_add, shift_bands A h hp hb, add_zero] at e
    exact ⟨m,e⟩

theorem kernel_old {b s : ℕ} (he : b+s = R+1) (w : ℕ → A.neg) :
    (∃ m, poly A m = (v (K := K)^b) ((v (K := K)^s) w)) ↔ eta A w = 0 := by
  rw [← mul_apply_eq_comp, ← pow_add, he, ← g_exact,← nil_iff]
  exact Iff.of_eq (congrArg (· = 0) ((pencil A).gp (R+1) w))

theorem saturated (h : A.I) (hp : Pure A) (hn : PureN A)
    {b s a : ℕ} (he : b+s = R+1) (hs : 0 < s) (ha : a ≤ b)
    (z : ℕ → A.neg) :
    (∃ m, trial A s a b (m,z) = 0) ↔ part A (s+a) b z = 0 := by
  have hb : b ≤ R+1 := by omega
  rw [part_eq]
  constructor
  · rintro ⟨m,u⟩
    rw [trial_zero] at u
    obtain ⟨f,w,hw⟩ := normal A h hp hb s u.1
    have hz : theta A a b w = 0 := (remainder A hs a m z f w hw).symm.trans u.2
    obtain ⟨q,hq⟩ := theta_n A h hn ha hb hz
    have hz' : eta A (w - (v (K := K)^a) q) = 0 := by rw [map_sub,eta_pow,hq,sub_self]
    obtain ⟨n,hn'⟩ := (kernel_old A he _).mpr hz'
    refine ⟨m - (v (K := K)^s) f - n,q,?_⟩
    rw [map_sub,hw,hn',pow_add,mul_apply_eq_comp, ← map_sub]
    simp only [map_sub,map_add]
    abel
  · rintro ⟨m,q,hq⟩
    have e := trial_exact A h hp hb hs a hq
    rw [show (m,z + (v (K := K)^(s+a)) q) =
        (m,z) + ((0 : ℕ → A.neg),(v (K := K)^(s+a)) q) by simp,
      map_add,trial_shift A h hp hb,add_zero] at e
    exact ⟨m,e⟩

end Pair

end TiedBlocks

end
end CommutingLifts
