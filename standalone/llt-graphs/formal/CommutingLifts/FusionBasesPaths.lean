module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Order.Basic

/-!
# Shared initial paths as an integral overlap matrix
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace Fiber

variable {ι : Type*}

/-- The diagonal is the length, an off-diagonal entry the common initial length. -/
structure Paths (s : ι → ι → ℤ) : Prop where
  nonneg (i j) : 0 ≤ s i j
  symm (i j) : s i j = s j i
  triangle (i j l) : min (s i j) (s j l) ≤ s i l

variable {s : ι → ι → ℤ}

theorem Paths.bound (h : Paths s) (i j : ι) : s i j ≤ s i i := by
  have a := h.triangle i j i
  rw [h.symm j i, min_self] at a
  exact a

/-- Reuse the first a edges of the path to q, then append k new ones. -/
def graft (s : ι → ι → ℤ) (q : ι) (a k : ℤ) : Option ι → Option ι → ℤ
  | none, none => a+k
  | none, some j => min a (s q j)
  | some i, none => min a (s i q)
  | some i, some j => s i j

theorem Paths.graft (h : Paths s) {q : ι} {a k : ℤ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) : Paths (Fiber.graft s q a k) where
  nonneg := by
    rintro (_|i) (_|j) <;> simp only [Fiber.graft]
    · omega
    · exact le_min ha (h.nonneg _ _)
    · exact le_min ha (h.nonneg _ _)
    · exact h.nonneg _ _
  symm := by
    rintro (_|i) (_|j) <;> simp only [Fiber.graft]
    · rw [h.symm]
    · rw [h.symm]
    · exact h.symm _ _
  triangle := by
    rintro (_|i) (_|j) (_|l) <;> simp only [Fiber.graft]
    · omega
    · omega
    · omega
    · have := h.triangle q j l
      omega
    · omega
    · have := h.triangle i q l
      omega
    · have := h.triangle i j q
      omega
    · exact h.triangle _ _ _

/-- A level set through one endpoint of a path. -/
def cut (s : ι → ι → ℤ) (i : ι) (d : ℤ) : Set ι := {j | d ≤ s i j}

theorem Paths.nested (h : Paths s) {i j l : ι} {a b : ℤ} (ab : a ≤ b)
    (hi : l ∈ cut s i a) (hj : l ∈ cut s j b) : cut s j b ⊆ cut s i a := by
  change a ≤ s i l at hi
  change b ≤ s j l at hj
  intro z hz
  change b ≤ s j z at hz
  change a ≤ s i z
  have t := h.triangle i l j
  rw [h.symm l j] at t
  have := h.triangle i j z
  omega

theorem Paths.prefix (h : Paths s) {p q i : ι} {a : ℤ} (ha : a ≤ s p q) :
    min a (s p i) = min a (s q i) := by
  have x := h.triangle p q i
  have y := h.triangle q p i
  rw [h.symm q p] at y
  omega

end Fiber

end FusionBases

end
end CommutingLifts
