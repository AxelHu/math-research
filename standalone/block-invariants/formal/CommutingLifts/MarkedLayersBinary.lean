module
public import CommutingLifts.MarkedLayersTwoGroups

/-!
# The explicit six-dimensional binary representation on both sides
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Small

abbrev V := ZMod 2 × ZMod 2 × ZMod 2
abbrev D := V × V

/-- Coordinates on 1,t,t^2 with t^3 = t+1. -/
def times (v : V) : V := (v.2.2, v.1+v.2.2, v.2.1)
def square (v : V) : V := (v.1, v.2.2, v.2.1+v.2.2)
def swap (v : V) : V := (v.1, v.2.2, v.2.1)

def scalar (x : Y) : V → V := times^[x.toAdd.val]
def frob (i : C) : V → V := square^[i.toAdd.val]

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem scalar_mul : ∀ x y t, scalar (x*y) t = scalar x (scalar y t) := by decide +kernel
theorem frob_mul : ∀ i j t, frob (i*j) t = frob i (frob j t) := by decide +kernel
theorem intertwine : ∀ i x t, frob i (scalar x t) = scalar (act i x) (frob i t) := by
  decide +kernel
theorem reverse : ∀ i t, swap (frob i t) = frob i⁻¹ (swap t) := by decide +kernel

theorem scalar_add : ∀ x t u, scalar x (t+u) = scalar x t + scalar x u := by decide +kernel
theorem frob_add : ∀ i t u, frob i (t+u) = frob i t + frob i u := by decide +kernel

theorem detects : ∀ x i, scalar x (frob i (1,0,0)) = (1,0,0) →
    scalar x (frob i (0,1,0)) = (0,1,0) → x = 1 ∧ i = 1 := by decide +kernel

variable (b : Bool)

def linearAction (g : E b) (v : D) : D :=
  (scalar g.left.1 (frob g.right v.1), scalar g.left.2 (frob (sign b g.right) v.2))

theorem one_action (x : D) : linearAction b 1 x = x := by cases b <;> rfl

theorem mul_action (g h : E b) (x : D) :
    linearAction b (g*h) x = linearAction b g (linearAction b h x) := by
  apply Prod.ext
  · change scalar (g.left.1 * act g.right h.left.1) (frob (g.right*h.right) x.1) =
      scalar g.left.1 (frob g.right (scalar h.left.1 (frob h.right x.1)))
    rw [scalar_mul, frob_mul, intertwine]
  · change scalar (g.left.2 * act (sign b g.right) h.left.2)
      (frob (sign b (g.right*h.right)) x.2) =
      scalar g.left.2 (frob (sign b g.right) (scalar h.left.2 (frob (sign b h.right) x.2)))
    rw [sign_mul, scalar_mul, frob_mul, intertwine]

abbrev Ω := MulAut (Multiplicative D)

def linearEquiv (g : E b) : D ≃+ D :=
    { toFun := linearAction b g
      invFun := linearAction b g⁻¹
      left_inv := by intro v; rw [← mul_action, inv_mul_cancel, one_action]
      right_inv := by intro v; rw [← mul_action, mul_inv_cancel, one_action]
      map_add' := by intro v w; simp only [linearAction, Prod.fst_add, Prod.snd_add,
        frob_add, scalar_add]; rfl }
def embed : E b →* Ω where
  toFun g := AddEquiv.toMultiplicative (linearEquiv b g)
  map_one' := by
    apply MulEquiv.ext
    intro v
    exact congrArg Multiplicative.ofAdd (one_action b v.toAdd)
  map_mul' g h := by
    apply MulEquiv.ext
    intro v
    exact congrArg Multiplicative.ofAdd (mul_action b g h v.toAdd)

theorem faithful : Function.Injective (embed b) := by
  apply (injective_iff_map_eq_one (embed b)).mpr
  intro g hg
  have all (v : V) : linearAction b g (v,v) = (v,v) :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hg (Multiplicative.ofAdd (v,v)))
  have h := detects g.left.1 g.right
    (congrArg Prod.fst (all (1,0,0))) (congrArg Prod.fst (all (0,1,0)))
  have j := detects g.left.2 (sign b g.right)
    (congrArg Prod.snd (all (1,0,0))) (congrArg Prod.snd (all (0,1,0)))
  exact SemidirectProduct.ext (Prod.ext h.1 j.1) h.2

end Small

end MarkedLayers

end
end CommutingLifts
