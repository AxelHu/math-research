import CutOverlaps.StepSignal

/-! The planar geometric interface. A single triple of equal-length
continuations works for every pair of outer and stopped prefixes.
Its accuracy may be chosen after the transverse area and size
constants have been fixed. -/
noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Step
open TestGeometry

structure Planar {A : Type*} (f : A → ℂ → ℂ) (Z : Set ℂ) where
  signal : ∀ {m : ℕ}, Word A m → ℂ → ℂ

def detPlane (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

variable {A : Type*} [Nonempty A] {f : A → ℂ → ℂ} {Z : Set ℂ} {l : ℕ}

def PlaneBound (q : Planar f Z) (a h ξ : ℝ) (v₀ v₁ v₂ : Word A l) : Prop :=
  ∀ {m n : ℕ} (W : Word A m) (P : Word A n),
    ∃ z₀ z₁ z₂ : ℂ,
      a * size f Z P ^ 2 ≤ |detPlane (z₁-z₀) (z₂-z₀)| ∧
      ‖z₁-z₀‖ ≤ h * size f Z P ∧ ‖z₂-z₀‖ ≤ h * size f Z P ∧
      (∀ t ∈ Z, dist (q.signal W (product f P (product f v₀ t))) z₀ ≤ ξ * size f Z P) ∧
      (∀ t ∈ Z, dist (q.signal W (product f P (product f v₁ t))) z₁ ≤ ξ * size f Z P) ∧
      (∀ t ∈ Z, dist (q.signal W (product f P (product f v₂ t))) z₂ ≤ ξ * size f Z P)

def Planar.Separated (q : Planar f Z) : Prop :=
  ∃ a h : ℝ, 0 < a ∧ 0 < h ∧ ∀ ξ : ℝ, 0 < ξ →
    ∃ l : ℕ, ∃ v₀ v₁ v₂ : Word A l, PlaneBound q a h ξ v₀ v₁ v₂

end CutOverlaps.Step
