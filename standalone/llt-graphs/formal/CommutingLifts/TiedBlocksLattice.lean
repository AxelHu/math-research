module
public import CommutingLifts.TiedBlocksDivision

/-!
# The common lattice in the rectangle and strip calculation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TiedBlocks

open scoped Classical

open Module LinearMap
open DoublePass

variable {K D G : Type*} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup G] [Module K G]

structure Pencil (K D G : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup G] [Module K G] where
  p : End K (ℕ → D)
  t : End K G
  g : (ℕ → D) →ₗ[K] G
  surj : Function.Surjective g
  exact : ∀ f, g f = 0 ↔ ∃ m, p m = f
  ps : ∀ f, p (v (K := K) f) = v (K := K) (p f)
  gs : ∀ f, g (v (K := K) f) = t (g f)

namespace Pencil

variable (L : Pencil K D G)

theorem pp (j : ℕ) (f : ℕ → D) : L.p ((v (K := K)^j) f) = (v (K := K)^j) (L.p f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, L.ps, ih]

theorem gp (j : ℕ) (f : ℕ → D) : L.g ((v (K := K)^j) f) = (L.t^j) (L.g f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ' L.t, mul_apply_eq_comp, mul_apply_eq_comp, L.gs, ih]

@[simp] theorem kill (f : ℕ → D) : L.g (L.p f) = 0 := (L.exact _).mpr ⟨f,rfl⟩

def lat (b : ℕ) := (range (L.t^b)).comap L.g

def joint (b : ℕ) : ((ℕ → D) × (ℕ → D)) →ₗ[K] (ℕ → D) :=
  L.p.comp (LinearMap.fst ..) - (v^b).comp (LinearMap.snd ..)

theorem joint_def (b : ℕ) (m z : ℕ → D) :
    L.joint b (m,z) = L.p m - (v (K := K)^b) z := rfl

theorem mem_lat {b : ℕ} {f : ℕ → D} :
    f ∈ L.lat b ↔ ∃ m w, L.p m + (v (K := K)^b) w = f := by
  change L.g f ∈ range (L.t^b) ↔ _
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨w,rfl⟩ := L.surj a
    have hh : L.g (f - (v (K := K)^b) w) = 0 := by rw [map_sub, L.gp, h, sub_self]
    obtain ⟨m,hm⟩ := (L.exact _).mp hh
    exact ⟨m,w,by rw [hm, sub_add_cancel]⟩
  · rintro ⟨m,w,rfl⟩
    exact ⟨L.g w, by rw [map_add,L.kill,L.gp,zero_add]⟩

theorem lat_range (b : ℕ) : range (L.joint b) = L.lat b := by
  ext f
  rw [L.mem_lat]
  constructor
  · rintro ⟨⟨m,z⟩,rfl⟩
    exact ⟨m,-z, by rw [L.joint_def, map_neg,sub_eq_add_neg]⟩
  · rintro ⟨m,w,rfl⟩
    exact ⟨(m,-w),by rw [L.joint_def, map_neg, sub_neg_eq_add]⟩

abbrev Space (b l : ℕ) := (Fin l → D) × (G ⧸ range (L.t^b))

def pack (b l : ℕ) : (ℕ → D) →ₗ[K] L.Space b l :=
  (front l).prod ((range (L.t^b)).mkQ.comp (L.g.comp (skip l)))

theorem pack_surj (b l : ℕ) : Function.Surjective (L.pack b l) := by
  rintro ⟨a,c⟩
  obtain ⟨f,rfl⟩ := front_surj (K := K) l a
  obtain ⟨q,rfl⟩ := ((range (L.t^b)).mkQ_surjective.comp L.surj) c
  refine ⟨f + (v (K := K)^l) (q - skip (K := K) l f),Prod.ext ?_ ?_⟩
  · change front (K := K) l _ = _
    rw [map_add, front_shift, add_zero]
  · change (range (L.t^b)).mkQ (L.g (skip (K := K) l _)) = _
    rw [map_add, skip_shift, add_sub_cancel]
    rfl

theorem pack_zero {b l : ℕ} {f : ℕ → D} :
    L.pack b l f = 0 ↔ ∃ q ∈ L.lat b, (v (K := K)^l) q = f := by
  change (front (K := K) l f, (range (L.t^b)).mkQ (L.g (skip (K := K) l f))) = (0,0) ↔ _
  rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨_,h',shift_skip h⟩
  · rintro ⟨q,hq,rfl⟩
    rw [skip_shift]
    exact ⟨front_shift ..,hq⟩

theorem ker_add (b l : ℕ) : range L.p ⊔ ker (L.pack b l) = L.lat (l+b) := by
  ext f
  rw [Submodule.mem_sup, L.mem_lat]
  constructor
  · rintro ⟨_,⟨m,rfl⟩,z,hz,rfl⟩
    obtain ⟨q,hq,rfl⟩ := L.pack_zero.mp hz
    obtain ⟨n,w,rfl⟩ := L.mem_lat.mp hq
    exact ⟨m + (v (K := K)^l) n,w,by
      rw [pow_add, mul_apply_eq_comp, map_add, map_add, L.pp, add_assoc]⟩
  · rintro ⟨m,w,rfl⟩
    refine ⟨_,⟨m,rfl⟩,_,L.pack_zero.mpr ⟨(v (K := K)^b) w,?_,rfl⟩,by
      rw [pow_add,mul_apply_eq_comp]⟩
    exact L.mem_lat.mpr ⟨0,w,by simp⟩

theorem ker_joint (b l : ℕ) : range (L.joint b) ⊔ ker (L.pack b l) = L.lat b := by
  rw [L.lat_range, sup_eq_left]
  intro f hf
  obtain ⟨q,hq,rfl⟩ := L.pack_zero.mp hf
  obtain ⟨m,w,rfl⟩ := L.mem_lat.mp hq
  refine L.mem_lat.mpr ⟨(v (K := K)^l) m, (v (K := K)^l) w, ?_⟩
  rw [map_add, L.pp]
  exact congrArg (_ + ·) (commuteAt (Commute.pow_pow_self _ _ _) w)

end Pencil

end TiedBlocks

end
end CommutingLifts
