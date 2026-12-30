module
public import CommutingLifts.PrismArcsExact
public import Mathlib.LinearAlgebra.Pi

/-!
# Splitting the short exact sequence over the ground ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

variable {S : Type*} [CommRing S]

def corner (a b : S) := multiples S a ⊔ multiples S b
abbrev Residue (a b : S) := S ⧸ corner a b

section

variable {V H : Type*} [AddCommGroup V] [AddCommGroup H] [Module S V] [Module S H]

def fromQuotient (J : Submodule S S) (v : V) (hv : ∀ r ∈ J, r • v = 0) :
    (S ⧸ J) →ₗ[S] V :=
  J.liftQ ((LinearMap.id : S →ₗ[S] S).smulRight v) (by
    intro r hr
    exact hv r hr)

theorem fromQuotient_apply (J : Submodule S S) (v : V) (hv : ∀ r ∈ J, r • v = 0) (r : S) :
    fromQuotient J v hv (J.mkQ r) = r • v := rfl

def kernelSplit (J : Submodule S S) (f : V →ₗ[S] H)
    (onto : Function.Surjective f) (kill : ∀ r ∈ J, ∀ v : V, r • v = 0)
    (e : H ≃ₗ[S] (S ⧸ J)) : ((S ⧸ J) × f.ker) ≃ₗ[S] V := by
  let v := (onto (e.symm (J.mkQ 1))).choose
  have hv : e (f v) = J.mkQ 1 := by
    rw [show f v = _ from (onto (e.symm (J.mkQ 1))).choose_spec,e.apply_symm_apply]
  let j := fromQuotient J v (fun r hr => kill r hr v)
  have hj (z) : e (f (j z)) = z := by
    obtain ⟨a,rfl⟩ := J.mkQ_surjective z
    rw [show j (J.mkQ a) = a • v from rfl,map_smul,map_smul,hv,← map_smul,smul_eq_mul,mul_one]
  refine LinearEquiv.ofBijective (j.coprod f.ker.subtype) ⟨?_,?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    change j a + b.val = j c + d.val at h
    have hh := congrArg (fun t => e (f t)) h
    simp only [map_add,hj,show f b.val = 0 from b.property,
      show f d.val = 0 from d.property,add_zero] at hh
    subst c
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  · intro x
    have hk : x - j (e (f x)) ∈ f.ker := by
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact e.injective (hj _).symm
    refine ⟨(e (f x),⟨_,hk⟩),?_⟩
    change j (e (f x)) + (x - j (e (f x))) = x
    abel

end

namespace Board

variable {R : Type*} [CommRing R] [Algebra S R] (p : Board R) {a b : S}

theorem kill_corner (ha : p.A = algebraMap S R a) (hb : p.B = algebraMap S R b)
    (r : S) (hr : r ∈ corner a b) (v : (p.W S).Space) : r • v = 0 := by
  obtain ⟨i,j,rfl⟩ := (mem_both S a b r).mp hr
  obtain ⟨z,rfl⟩ := (p.W S).onto v
  rw [← map_smul,Cell.exact,W_lo]
  obtain ⟨hx,hy⟩ := (p.W_hi S _).mp z.property
  refine ⟨algebraMap S R i * z.val,algebraMap S R j * z.val,?_,?_,?_⟩
  · linear_combination algebraMap S R i * hy
  · linear_combination algebraMap S R j * hx
  · change _ = (a * i + b * j) • z.val
    rw [Algebra.smul_def,map_add,map_mul,map_mul,← ha,← hb]
    linear_combination algebraMap S R i * hx + algebraMap S R j * hy

def even_step (ha : p.A = algebraMap S R a) (hb : p.B = algebraMap S R b)
    (sur : Function.Surjective (p.centralMap S)) (sur' : Function.Surjective (p.up.centralMap S))
    (e : (p.homology true S).Space ≃ₗ[S] Residue a b) :
    (p.up.up.up.up.T S).Space ≃ₗ[S] (Residue a b × (p.T S).Space) :=
  (p.four S).symm.trans
    ((kernelSplit (corner a b) _ sur (p.kill_corner ha hb) e).symm.trans
      ((LinearEquiv.refl S _).prodCongr (p.kernelEquiv S sur').symm))

def odd_step (sur' : Function.Surjective (p.up.centralMap S))
    (h : ∀ z : (p.homology true S).Space, z = 0) :
    (p.up.up.up.up.T S).Space ≃ₗ[S] (p.T S).Space := by
  have he : (p.centralMap S).ker = ⊤ := by
    ext
    exact iff_of_true (h _) (Submodule.mem_top)
  exact (p.four S).symm.trans ((Submodule.topEquiv.symm.trans
    (LinearEquiv.ofEq _ _ he.symm)).trans (p.kernelEquiv S sur').symm)

end Board

end PrismArcs

end
end CommutingLifts
