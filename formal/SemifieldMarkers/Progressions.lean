import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

import Mathlib.Tactic.LinearCombination
/-! The exact polynomial indicator used in the centre-dependent
progression argument. Tests and labels may depend arbitrarily on the
centre; the following statements do not assume polynomial dependence
on that centre. -/

namespace SemifieldMarkers.Progressions

open Finset
open scoped BigOperators

variable {p u : ℕ} [Fact p.Prime]

abbrev Vec (p u : ℕ) := Fin u → ZMod p

def delta (z : ZMod p) : ZMod p := 1 - z^(p-1)

theorem delta_eq (z : ZMod p) :
    delta z = if z=0 then 1 else 0 := by
  split
  · rename_i h
    subst z
    have hpos : p-1 ≠ 0 := by
      have h := (Fact.out : p.Prime).one_lt
      omega
    simp [delta,hpos]
  · rename_i h
    simp [delta,ZMod.pow_card_sub_one_eq_one h]

def arithmeticMask (x y z : Vec p u) : ZMod p :=
  ∏ j, delta (y j+z j-2*x j)

def testMask {ι : Type*} [Fintype ι] (R : ι → Vec p u → ZMod p)
    (b : Vec p u) : ZMod p :=
  ∏ i, delta (R i b)

theorem arithmetic_eq_one {x y z : Vec p u}
    (h : ∀ j, y j+z j-2*x j=0) : arithmeticMask x y z=1 := by
  unfold arithmeticMask
  simp [delta_eq,h]

theorem arithmetic_eq_zero {x y z : Vec p u} {j : Fin u}
    (h : y j+z j-2*x j≠0) : arithmeticMask x y z=0 := by
  unfold arithmeticMask
  exact prod_eq_zero (mem_univ j) (by simp [delta_eq,h])

theorem tests_eq_one {ι : Type*} [Fintype ι] {R : ι → Vec p u → ZMod p}
    {b : Vec p u} (h : ∀ i, R i b = 0) : testMask R b=1 := by
  unfold testMask
  simp [delta_eq,h]

theorem tests_eq_zero {ι : Type*} [Fintype ι] {R : ι → Vec p u → ZMod p}
    {b : Vec p u} {i : ι} (h : R i b ≠ 0) : testMask R b=0 := by
  unfold testMask
  exact prod_eq_zero (mem_univ i) (by simp [delta_eq,h])

theorem step_pair {x y z : Vec p u} (h : ∀ j, y j+z j-2*x j=0) :
    y=x+(y-x) ∧ z=x-(y-x) := by
  constructor
  · abel
  · funext j
    change z j = x j-(y j-x j)
    linear_combination h j

/-- On a set with no surviving nonzero progression, the actual product
of the two families of polynomial indicators is exactly a diagonal tensor. -/
theorem diagonal_of_no_progression {ι : Type*} [Fintype ι] (S : Set (Vec p u))
    (R : S → ι → Vec p u → ZMod p) (hzero : ∀ x i, R x i 0 = 0)
    (hn : ∀ (x : S) (b : Vec p u), b ≠ 0 →
      (x:Vec p u)+b ∈ S → (x:Vec p u)-b ∈ S → (∀ i, R x i b = 0) → False)
    (x y z : S) [DecidableEq S] :
    arithmeticMask (x:Vec p u) (y:Vec p u) (z:Vec p u) * testMask (R x) ((y:Vec p u)-(x:Vec p u)) =
      if x=y ∧ x=z then 1 else 0 := by
  by_cases h : x=y ∧ x=z
  · obtain ⟨rfl,rfl⟩ := h
    rw [if_pos ⟨rfl,rfl⟩,sub_self,tests_eq_one (hzero x)]
    rw [arithmetic_eq_one (fun j => by ring),mul_one]
  · rw [if_neg h]
    by_cases hx : ∀ j, (y:Vec p u) j+(z:Vec p u) j-2*(x:Vec p u) j=0
    · obtain ⟨hy,hz⟩ := step_pair hx
      let b : Vec p u := (y:Vec p u)-(x:Vec p u)
      have hne : b ≠ 0 := by
        intro e
        apply h
        constructor
        · change (y:Vec p u) = (x:Vec p u)+b at hy
          rw [e,add_zero] at hy
          exact Subtype.ext hy.symm
        · change (z:Vec p u) = (x:Vec p u)-b at hz
          rw [e,sub_zero] at hz
          exact Subtype.ext hz.symm
      by_cases hr : ∀ i, R x i b=0
      · exact False.elim (hn x b hne (hy ▸ y.property) (hz ▸ z.property) hr)
      · push Not at hr
        obtain ⟨i,hi⟩ := hr
        rw [tests_eq_zero hi,mul_zero]
    · push Not at hx
      obtain ⟨j,hj⟩ := hx
      rw [arithmetic_eq_zero hj,zero_mul]

end SemifieldMarkers.Progressions
