module
public import CommutingLifts.CollisionsDegree
public import CommutingLifts.CollisionsRadial

/-!
# Unimodularity of simultaneous centering in the separated coordinates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions MvPolynomial Matrix
open scoped Classical
namespace Bridge

variable {K T V C L : Type*} [LinearOrder T]
    [LinearOrder V] [LinearOrder C] [LinearOrder L]
    [Fintype T] [Fintype V] [Fintype C] [Fintype L]
    [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s) (A : Stock V L)


section
variable {I J U R : Type*} [Fintype I] [CommRing R] (P : Matrix U I R)

theorem each_column (i : I) : P.col i ∈ P.mulVecLin.range :=
  ⟨Pi.single i 1,Matrix.mulVec_single_one P i⟩

theorem factor_matrix (Q : Matrix U J R)
    (h : ∀ j, Q.col j ∈ P.mulVecLin.range) : ∃ M, P * M = Q := by
  choose f hf using (show ∀ j, ∃ x, P *ᵥ x = Q.col j from h)
  refine ⟨Matrix.of fun i j => f j i, Matrix.ext fun w j => ?_⟩
  exact congrFun (hf j) w

theorem columns [Fintype J] (Q : Matrix U J R) :
    Q.mulVecLin.range ≤ P.mulVecLin.range ↔ ∀ j, Q.col j ∈ P.mulVecLin.range := by
  refine ⟨fun h j => h (each_column Q j),fun h x hx => ?_⟩
  obtain ⟨M,rfl⟩ := factor_matrix P Q h
  obtain ⟨v,rfl⟩ := hx
  exact ⟨_,mulVec_mulVec v P M⟩

theorem equal_range [DecidableEq I] (M : Matrix I I R) (h : IsUnit M.det) :
    (P * M).mulVecLin.range = P.mulVecLin.range := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,mulVec_mulVec v P M⟩
  · rintro _ ⟨v,rfl⟩
    refine ⟨M⁻¹ *ᵥ v,?_⟩
    change (P * M) *ᵥ (M⁻¹ *ᵥ v) = P *ᵥ v
    rw [mulVec_mulVec,Matrix.mul_assoc,Matrix.mul_nonsing_inv M h,Matrix.mul_one]

theorem det_map_fixed {S : Type*} [CommRing S] [Algebra S R]
    [LinearOrder I] (M : Matrix I I R) (f : R →ₐ[S] R) (h : f M.det = M.det) :
    (M.map f).det = M.det := by
  exact (f.toRingHom.map_det M).symm.trans h

theorem same_det {S : Type*} [CommRing S] [Algebra S R]
    [LinearOrder I] [IsDomain R] (P M : Matrix I I R) (f : R →ₐ[S] R)
    (h : P * M = P.map f) (hp : P.det ≠ 0) (hf : f P.det = P.det) : M.det = 1 := by
  apply mul_left_cancel₀ hp
  rw [mul_one,← Matrix.det_mul,h]
  exact det_map_fixed P f hf

theorem preserve_range {S : Type*} [CommRing S] [Algebra S R]
    [LinearOrder I] [IsDomain R] (B : Matrix I I R) (f : R →ₐ[S] R)
    (hinj : ∀ {M N : Matrix I I R}, P * M = P * N → M = N)
    (hp : P.map f = P) (hn : B.det ≠ 0) (ht : B.IsLowerTriangular) (hf : ∀ i, f (B i i) = B i i)
    (h : ∀ i, ((P * B).map f).col i ∈ (P * B).mulVecLin.range) :
    ((P * B).map f).mulVecLin.range = (P * B).mulVecLin.range := by
  obtain ⟨M,he⟩ := factor_matrix _ _ h
  have hc : B * M = B.map f := by
    apply hinj
    rw [Matrix.mul_assoc,Matrix.map_mul,hp] at he
    exact he
  have hk : f B.det = B.det := by
    rw [B.det_of_isLowerTriangular ht,map_prod]
    exact Finset.prod_congr rfl fun i _ => hf i
  have hd := same_det B M f hc hn hk
  rw [← he]
  exact equal_range _ M (by rw [hd]; exact isUnit_one)

end

theorem diag_fixed (hc : Function.Injective D.c) (π : Part s)
    (q : T → T) (hq : ∀ i j, π (D.c i) (D.c j) → q i = q j) :
    ∀ i, center K q (entry D A K π i i) = entry D A K π i i := by
  intro i
  rw [entry_diag D A hc,product,map_prod]
  apply Finset.prod_congr rfl
  intro e _
  rw [map_pow,center_delta (hq _ _ e.property)]

theorem fixed_bot (hc : Function.Injective D.c) (q : T → T) :
    (D.whole A K ⊥).map (center K q) = D.whole A K ⊥ := by
  ext w i : 1
  exact fix_constant (bot_homogeneous D A (K := K) hc w i) (center K q)

/-- Recentered generators still form a basis, even though centering is
not an automorphism. Use the relative determinant inside the separated image. -/
theorem change_frame (hc : Function.Injective D.c) (hg : Function.Surjective g.tag)
    (π : Part s) (q : T → T) (hq : ∀ i j, π (D.c i) (D.c j) → q i = q j) :
    ((frame D A K π).map (center K q)).mulVecLin.range = space D A K π := by
  apply preserve_range (D.whole A K ⊥) (entry D A K π) (center K q)
  · exact fun {_ _} => D.cancel A ⊥
  · exact fixed_bot D A (K := K) hc q
  · exact (axes D A hc K π).full_rank
  · exact (axes D A hc K π).global_lower
  · exact diag_fixed D A (K := K) hc π q hq
  · intro j
    exact recenter D A hc hg π q hq (each_column (frame D A K π) j)

end Bridge

end Collisions

end
end CommutingLifts
