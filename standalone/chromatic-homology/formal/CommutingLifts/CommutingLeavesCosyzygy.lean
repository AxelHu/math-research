module
public import CommutingLifts.CommutingLeavesStable

/-!
# A concrete coinduced resolution and the degree conventions for Tate cohomology
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Lattice

variable {R G : Type} [CommRing R] [Group G]
variable {A B C D E F : Lattice R G}

variable (A : Lattice R G)

abbrev cofree : Lattice R G where
  V := G → A.V
  ρ := {
    toFun g := {
      toFun u h := A.ρ g (u (g⁻¹*h))
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    map_one' := by
      ext u h
      change A.ρ 1 (u (1⁻¹*h)) = u h
      simp
    map_mul' := by
      intro g h
      ext u k
      change A.ρ (g*h) (u ((g*h)⁻¹*k)) = A.ρ g (A.ρ h (u (h⁻¹*(g⁻¹*k))))
      rw [mul_inv_rev, mul_assoc, mul_act] }

lemma cofree_apply (g : G) (x : G → A.V) (h : G) :
    A.cofree.ρ g x h = A.ρ g (x (g⁻¹*h)) := rfl

theorem cofree_weak [Fintype G] : A.cofree.Weak := by
  let t : Lin A.cofree A.cofree :=
    { toFun := fun u k => if k=1 then u 1 else 0
      map_add' := by intros; funext k; simp; split <;> simp
      map_smul' := by intros; funext k; simp }
  refine ⟨t, ?_⟩
  apply LinearMap.ext
  intro x
  rw [tr_apply]
  funext h
  change (∑ g : G, (A.cofree.ρ g (t (A.cofree.ρ g⁻¹ x)) : G → A.V)) h = x h
  rw [Finset.sum_apply, sum_eq_single h]
  · simp [t]
  · intro g _ hg
    rw [cofree_apply]
    change A.ρ g (if g⁻¹*h=1 then _ else (0 : A.V)) = 0
    rw [ite_eq_right (mt inv_mul_eq_one.mp hg), map_zero]
  · simp

def based : Submodule R (G → A.V) := LinearMap.ker (LinearMap.proj 1)

def shift : Lattice R G where
  V := A.based
  ρ := {
    toFun g := {
      toFun u := ⟨fun h => A.ρ g (u.val (g⁻¹*h) - u.val g⁻¹), by
        change A.ρ g (u.val (g⁻¹*1) - u.val g⁻¹) = 0
        simp⟩
      map_add' u v := by
        apply Subtype.ext
        funext h
        change A.ρ g ((u.val (g⁻¹*h) + v.val (g⁻¹*h)) - (u.val g⁻¹ + v.val g⁻¹)) = _
        simp [map_sub]
        abel
      map_smul' n u := by
        apply Subtype.ext
        funext h
        change A.ρ g (n • u.val (g⁻¹*h) - n • u.val g⁻¹) =
          n • A.ρ g (u.val (g⁻¹*h) - u.val g⁻¹)
        rw [← smul_sub, map_smul] }
    map_one' := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext h
      change A.ρ 1 (x.val (1⁻¹*h) - x.val 1⁻¹) = x.val h
      simp [show x.val 1 = 0 from x.property]
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext k
      change A.ρ (g*h) (x.val ((g*h)⁻¹*k) - x.val (g*h)⁻¹) =
        A.ρ g (A.ρ h (x.val (h⁻¹*(g⁻¹*k)) - x.val h⁻¹) -
               A.ρ h (x.val (h⁻¹*g⁻¹) - x.val h⁻¹))
      rw [mul_inv_rev, mul_assoc, mul_act, ← map_sub, sub_sub_sub_cancel_right] }

def resolution : SES A A.cofree A.shift where
  i := {
    toFun x _ := x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  q := {
    toFun x := ⟨fun h => x h - x 1, sub_self _⟩
    map_add' x y := by
      apply Subtype.ext
      funext h
      change x h + y h - (x 1 + y 1) = x h - x 1 + (y h - y 1)
      abel
    map_smul' a x := by
      apply Subtype.ext
      funext h
      exact (smul_sub a (x h) (x 1)).symm }
  r := LinearMap.proj 1
  s := A.based.subtype
  hi := fun _ _ => rfl
  hq g x := by
    apply Subtype.ext
    funext h
    change A.ρ g (x (g⁻¹*h)) - A.ρ g (x (g⁻¹*1)) =
      A.ρ g ((x (g⁻¹*h) - x 1) - (x g⁻¹ - x 1))
    rw [mul_one, sub_sub_sub_cancel_right, map_sub]
  ri _ := rfl
  qi x := by
    apply Subtype.ext
    funext
    exact sub_self x
  qs x := by
    apply Subtype.ext
    funext h
    change x.val h - x.val 1 = x.val h
    rw [show x.val 1 = 0 from x.property, sub_zero]
  parts x := by
    funext h
    exact add_sub_cancel (x 1) (x h)

def iterShift : ℕ → Lattice R G
  | 0 => A
  | n+1 => (iterShift n).shift

/-- Degree zero is fixed elements modulo norms. A positive degree
takes this same quotient on the corresponding cosyzygy. -/
abbrev tate [Fintype G] (q : ℕ) := (A.iterShift q).Defect

end Lattice

end CommutingLeaves

end
end CommutingLifts
