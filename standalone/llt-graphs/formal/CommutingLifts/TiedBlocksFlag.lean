module
public import CommutingLifts.TiedBlocksLinearize

/-!
# The evaluation flag and its exact dimension change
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

theorem long_eval {x : End K V} {r : ℕ} (hx : x^r = 0) (f : ℕ → V) (j : ℕ) :
    ev x (r+j) f = ev x r f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc,ev_diff,ih,pow_add,hx,zero_mul,LinearMap.zero_apply,add_zero]

theorem eps_g (f : ℕ → A.neg) : eps A (g A f) = ev A.y (R+1) (lift A.neg.subtype f) := by
  rw [g,comp_apply,ev_inter (t A) (eps A) (eps_t A), long_eval A.yn]
  congr 1
  ext i
  change (f i).val + A.y 0 = (f i).val
  simp

theorem eps_range : range (eps A) = A.neg ⊔ A.neg.map A.y := by
  ext z
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨_,a.property,_,⟨_,b.property,rfl⟩,rfl⟩
  · rintro ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩

/-- Purity of the kernel of M → Q for the second operator. -/
def Pure : Prop := ∀ j ≤ R+1, ∀ z ∈ A.neg ⊔ A.neg.map A.y, z ∈ range (A.y^j) →
    ∃ w ∈ A.neg ⊔ A.neg.map A.y, (A.y^j) w = z

theorem faithful_at (h : A.I) (hp : Pure A) {j : ℕ} (hj : j ≤ R+1) (a : G A) :
    eps A a ∈ range (A.y^j) ↔ a ∈ range (t A^j) := by
  constructor
  · intro he
    unfold Pure at hp
    rw [← eps_range A] at hp
    obtain ⟨_,⟨w,rfl⟩,hw⟩ := hp j hj (eps A a) ⟨a,rfl⟩ he
    have ha : a - (t A^j) w ∈ range (t A^(R+1)) := by
      rw [← eps_ker A h,map_sub,eps_pow,hw,sub_self]
    simpa using (range (t A^j)).add_mem (imLower hj ha) (show (t A^j) w ∈ _ from ⟨w,rfl⟩)
  · rintro ⟨w,rfl⟩
    exact ⟨eps A w, (eps_pow ..).symm⟩

theorem faithful (h : A.I) (hp : Pure A) {j : ℕ} (hj : j ≤ R+1) :
    (pencil A).Faithful A.neg.subtype A.y (R+1) j := by
  intro q
  rw [← eps_g]
  exact faithful_at A h hp hj (g A q)

theorem k_eq [FiniteDimensional K V] (h : A.I) (hp : Pure A)
    {j : ℕ} (hj : j ≤ R+1) :
    (pencil A).k j + finrank K (V ⧸ ((A.neg ⊔ A.neg.map A.y) ⊔ range (A.y^j))) =
      finrank K (V ⧸ range (A.y^j)) := by
  let P := range (A.y^j)
  let I := range (eps A) ⊔ P
  have hf := imageSize (range (t A^j)).mkQ (P.mkQ.comp (eps A)) (by
    intro a
    rw [comp_apply,Submodule.mkQ_apply, Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    exact (faithful_at A h hp hj a).symm)
  rw [range_eq_top.mpr (Submodule.mkQ_surjective _), finrank_top] at hf
  have hr := residual (eps A) P.mkQ I.mkQ P.mkQ_surjective I.mkQ_surjective (by
    rw [Submodule.ker_mkQ,Submodule.ker_mkQ])
  have hh := (range (P.mkQ.comp (eps A))).finrank_quotient_add_finrank
  rw [hr,← hf,add_comm] at hh
  rw [← eps_range]
  exact hh

end Pair

end TiedBlocks

end
end CommutingLifts
