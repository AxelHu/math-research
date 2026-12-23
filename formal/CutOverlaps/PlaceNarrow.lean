import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set
open scoped Classical
namespace CutOverlaps.Places

/-- Each bound may determine which absolute value is used next.
Only the leaves, not individual balls, need be finite. -/
inductive Narrow : Set ℂ → Prop
  | finite {S : Set ℂ} (h : S.Finite) : Narrow S
  | cut {S : Set ℂ} (v : AbsoluteValue ℂ ℝ)
      (kind : IsNonarchimedean v ∨ ∃ ι : ℂ →+* ℂ, ∀ z, v z = ‖ι z‖)
      (h : ∀ R : ℝ, Narrow (S ∩ {z | v z ≤ R})) : Narrow S

end CutOverlaps.Places
