module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module

/-!
# Two nilpotent operators, alternating vectors and the truncation subspaces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open Finset
open scoped Classical

open Module LinearMap

/-- The actual truncation order is R+1. -/
structure Board (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (R : ℕ) where
  x : End K V
  y : End K V
  s : End K V
  xy : Commute x y
  ss : ∀ m, s (s m) = m
  sx : ∀ m, s (x m) = y (s m)
  xn : x^(R+1) = 0

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

theorem commuteAt {x y : End K V} (h : Commute x y) (v : V) :
    x (y v) = y (x v) :=
  DFunLike.congr_fun h.eq v

theorem imLower {x : End K V} {a b : ℕ} (hab : a ≤ b) :
    range (x^b) ≤ range (x^a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rintro _ ⟨m, rfl⟩
  exact ⟨(x^k) m, by rw [pow_add, mul_apply_eq_comp]⟩

theorem imApply {x y : End K V} (h : Commute x y) {a : ℕ} {m : V}
    (hm : m ∈ range (y^a)) : x m ∈ range (y^a) := by
  obtain ⟨m, rfl⟩ := hm
  exact ⟨x m, (commuteAt (h.pow_right _) m).symm⟩

namespace Board

theorem sy (m : V) : A.s (A.y m) = A.x (A.s m) := by
  rw [← A.ss m, ← A.sx, A.ss, A.ss]

theorem sxPow (j : ℕ) (m : V) : A.s ((A.x^j) m) = (A.y^j) (A.s m) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_succ' A.y, mul_apply_eq_comp, mul_apply_eq_comp, A.sx, ih]

theorem syPow (j : ℕ) (m : V) : A.s ((A.y^j) m) = (A.x^j) (A.s m) := by
  rw [← A.ss m, ← A.sxPow, A.ss, A.ss]

theorem yn : A.y^(R+1) = 0 := by
  ext m
  rw [← A.ss m, ← A.sxPow, A.xn, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

def neg : Submodule K V := ker (A.s + 1)
def box (a b : ℕ) : Submodule K V := range (A.x^a) ⊔ range (A.y^b)
def lose : Submodule K V := A.neg ⊔ A.box R R

@[simp] theorem mem_neg {m : V} : m ∈ A.neg ↔ A.s m = -m := by
  rw [neg, mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_eq_neg]

theorem box_iff {a b : ℕ} {m : V} :
    m ∈ A.box a b ↔ ∃ u v, (A.x^a) u + (A.y^b) v = m := by
  rw [box, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨u, v, rfl⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩

theorem box_flip {m : V} {a b : ℕ} (h : m ∈ A.box a b) : A.s m ∈ A.box b a := by
  obtain ⟨u, v, rfl⟩ := A.box_iff.mp h
  exact A.box_iff.mpr ⟨A.s v, A.s u, by rw [map_add, A.sxPow, A.syPow, add_comm]⟩

theorem box_le {a b i j : ℕ} (ha : a ≤ i) (hb : b ≤ j) :
    A.box i j ≤ A.box a b := sup_le_sup (imLower ha) (imLower hb)

theorem flipped {a : ℕ} {m : V} (h : m ∈ range (A.y^a)) :
    A.s m ∈ range (A.x^a) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, (A.syPow _ _).symm⟩

theorem flipped' {a : ℕ} {m : V} (h : m ∈ range (A.x^a)) :
    A.s m ∈ range (A.y^a) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨_, (A.sxPow _ _).symm⟩

theorem x_kill {m : V} (hm : m ∈ range (A.x^R)) : A.x m = 0 := by
  obtain ⟨m, rfl⟩ := hm
  rw [← mul_apply_eq_comp, ← pow_succ', A.xn, LinearMap.zero_apply]

theorem y_kill {m : V} (hm : m ∈ range (A.y^R)) : A.y m = 0 := by
  obtain ⟨m, rfl⟩ := hm
  rw [← mul_apply_eq_comp, ← pow_succ', A.yn, LinearMap.zero_apply]

theorem x_box {m : V} (hm : m ∈ A.box R R) : A.x m ∈ range (A.y^R) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
  rw [map_add, A.x_kill hu, zero_add]
  exact imApply A.xy hv

theorem y_box {m : V} (hm : m ∈ A.box R R) : A.y m ∈ range (A.x^R) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hm
  rw [map_add, A.y_kill hv, add_zero]
  exact imApply A.xy.symm hu

end Board

end DoublePass

end
end CommutingLifts
