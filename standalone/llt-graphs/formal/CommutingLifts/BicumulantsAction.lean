module
public import CommutingLifts.BicumulantsWords
public import CommutingLifts.BicumulantsYoung

/-!
# Relabeling on the apolar columns of one bidegree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix
namespace Packed
variable {B G : Type*} [Fintype B] (D : Packed B G)

theorem covariance (u v : Word B G) (g : Perm B) :
    D.blank.top u (v.act g⁻¹) =
      (Perm.sign g : ℤ) * D.blank.top (u.act g) v := by
  have he : (v.act g⁻¹).whereTo = u.whereTo ↔ v.whereTo = (u.act g).whereTo := by
    constructor
    · intro h
      funext i
      simpa [Word.act] using congrFun h (g i)
    · intro h
      funext i
      simp [Word.act,h]
  rw [Board.top,Board.top]
  by_cases h : v.whereTo = (u.act g).whereTo
  · rw [ite_eq_left h,ite_eq_left (he.mpr h),trace,trace,Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun σ => ?_
    change _ = if ∀ i, u.whereTo ((g*σ) i) = D.blank.tag i ∧
      (u.plus (v.act g⁻¹)).exp ((g*σ) i) = D.blank.pos i then (Perm.sign (g*σ) : ℤ) else 0
    simp only [Word.act,Word.plus,Function.comp_apply,Perm.mul_apply,Perm.sign_mul,
      Units.val_mul]
    simp
    by_cases ht : ∀ i, u.whereTo (g (σ i)) = D.blank.tag i ∧
        u.exp (g (σ i)) + v.exp (σ i) = D.blank.pos i <;> simp [ht]
  · rw [ite_eq_right h,ite_eq_right (mt he.mp h),mul_zero]

end Packed

namespace Word

variable {B G K : Type*} [Fintype B] {d : Bi}

def turn (g : Perm B) (u : Piece B G d) : Piece B G d :=
  ⟨u.val.act g,(u.val.wt_act g).trans u.property⟩

def rho (B G K : Type*) [Fintype B] [Field K] (d : Bi) :
    Perm B →* Module.End K (Piece B G d → K) where
  toFun g :=
    { toFun := fun f u => ((Perm.sign g : ℤ) : K) * f (turn g u)
      map_add' := by intro f l; ext u; simp [mul_add]
      map_smul' := by intro a f; ext u; simp [mul_left_comm] }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext u
    change ((Perm.sign (1 : Perm B) : ℤ) : K) * f (turn 1 u) = f u
    simp
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext u
    change ((Perm.sign (g*h) : ℤ) : K) * f (turn (g*h) u) =
      ((Perm.sign g : ℤ) : K) * (((Perm.sign h : ℤ) : K) * f (turn h (turn g u)))
    rw [Perm.sign_mul,Units.val_mul,Int.cast_mul,mul_assoc]
    rfl

end Word

end Bicumulants

end
end CommutingLifts
