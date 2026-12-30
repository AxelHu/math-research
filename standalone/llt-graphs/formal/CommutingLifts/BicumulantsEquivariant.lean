module
public import CommutingLifts.BicumulantsFrame
public import CommutingLifts.BicumulantsDilate

/-!
# Equivariance under changes of parameters and positions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix Scale

namespace Board
variable {B G R K : Type*} [Fintype B] [Field K] [CommRing R] [Algebra K R]
  (D : Board B G R) (f : R →ₐ[K] R) (σ : Perm B) (a b : K)

def Compatible : Prop :=
  (∀ i, D.tag (σ i) = D.tag i) ∧
  (∀ i, f (D.X i) = algebraMap K R a * D.X (σ i)) ∧
  (∀ i, f (D.Y i) = algebraMap K R b * D.Y (σ i))

theorem change_of_points (h : D.Compatible f σ a b) (u : Word B G) (π : Perm B) :
    f (D.entry u (π * σ)) = algebraMap K R (power a b u.wt) * D.entry u π := by
  have he : (∀ i, u.whereTo ((π * σ) i) = D.tag i) ↔ ∀ i, u.whereTo (π i) = D.tag i := by
    constructor
    · intro h' i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [h.1]
      exact h' j
    · intro h' i
      rw [Perm.mul_apply,h',h.1]
  unfold entry Word.eval
  by_cases ht : ∀ i, u.whereTo (π i) = D.tag i
  · rw [ite_eq_left ht,ite_eq_left (he.mpr ht),map_prod]
    have hs : u.wt = ∑ i, u.exp ((π * σ) i) :=
      (Equiv.sum_comp (π * σ) u.exp).symm
    rw [hs,power,Prod.fst_sum,Prod.snd_sum,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib,map_prod]
    conv_rhs =>
      rhs
      rw [← Equiv.prod_comp σ]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [map_mul,map_pow,h.2.1,h.2.2,mul_pow,Perm.mul_apply]
    ring
  · rw [ite_eq_right ht,ite_eq_right (mt he.mp ht),map_zero,mul_zero]

end Board

namespace Frame
open Equiv Matrix Square
variable {B I K G R : Type*} [Fintype I] [Field K] [Fintype B]
  [CommRing R] [IsDomain R] [Algebra K R] {T : Filtered B I K}
  (F H J : Frame T G R)

def matrix := T.left.map (algebraMap K R) * F.A

omit [IsDomain R] in
theorem transform (f : R →ₐ[K] R) (σ : Perm B) (a b : K)
    (h : F.D.Compatible f σ a b) (π : Perm B) (j : I) :
    f (F.matrix (π * σ) j) = algebraMap K R (power a b (F.weight j)) * F.matrix π j := by
  rw [matrix,A,T.shuffle,T.shuffle,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro g _
  rw [map_mul,f.commutes,F.D.change_of_points _ _ _ _ h,Word.wt_act,weight]
  ring

theorem faithful {P Q : Matrix I I R} (h : F.matrix * P = F.matrix * Q) : P = Q := by
  obtain ⟨M,hm,hu⟩ := F.perfect
  have he := congrArg (Filtered.rows F.D F.dual * ·) h
  simp only [matrix,← Matrix.mul_assoc] at he
  exact Square.cancel_matrix F.regular (Square.cancel_matrix
    (Square.nonzero F.ne hm hu).1 (by simpa only [Bwd,Filtered.backward,← Matrix.mul_assoc] using he))

theorem intertwine (h : F.D.Refines H.D) :
    F.matrix * F.change H h = H.matrix := by
  rw [matrix,matrix,Matrix.mul_assoc,comparison]

theorem equivariant (h : F.D.Refines H.D) (f : R →ₐ[K] R) (σ : Perm B) (a b : K)
    (hf : F.D.Compatible f σ a b) (hh : H.D.Compatible f σ a b)
    (i j : I) :
    algebraMap K R (power a b (F.weight i)) * f (F.change H h i j) =
      algebraMap K R (power a b (H.weight j)) * F.change H h i j := by
  let P : Matrix I I R :=
    .of fun k l => algebraMap K R (power a b (F.weight k)) * f (F.change H h k l)
  let Q : Matrix I I R :=
    .of fun k l => algebraMap K R (power a b (H.weight l)) * F.change H h k l
  suffices he : F.matrix * P = F.matrix * Q by
    exact congrArg (fun M : Matrix I I R => M i j) (F.faithful he)
  ext π l
  have ht := congrArg f (congrArg (fun M : Matrix (Perm B) I R => M (π * σ) l)
    (F.intertwine H h))
  change f ((F.matrix * F.change H h) (π * σ) l) = f (H.matrix (π * σ) l) at ht
  rw [Matrix.mul_apply,map_sum,H.transform _ _ _ _ hh,← F.intertwine H h,
    Matrix.mul_apply,Finset.mul_sum] at ht
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Eq.trans ?_ (Eq.trans ht ?_)
  · apply sum_congr rfl
    intro k _
    simp only [P,of_apply,map_mul,F.transform _ _ _ _ hf]
    ring
  · apply sum_congr rfl
    intro k _
    simp only [Q,of_apply]
    ring

end Frame

end Bicumulants

end
end CommutingLifts
