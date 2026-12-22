import CutOverlaps

/-!
# Holomorphic injections on the original domain

Products are composed on the left. The law at a cut has independent
halves absolutely continuous with respect to the stationary law.
There is no additional input concerning the coordinates, the geometry
of the attractor or the distribution of long words.
-/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts RealMultipliers
open CutOverlaps CutOverlaps.Components CutOverlaps.History CutOverlaps.History.Sim
open scoped Classical

namespace DomainCheck

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω : Set ℂ} {φ : A → ℂ → ℂ}

def Capped (Ω : Set ℂ) (φ : A → ℂ → ℂ) (p : Process A) (d : ℝ) : Prop :=
  ∀ o ∈ Ω,
    let Y (w : Path A) := limUnder atTop (fun n : ℕ => composeMaps φ n w o)
    let χ := ∫ w, -Real.log ‖deriv (φ (w 0)) (Y (shift 1 w))‖ / Real.log 2 ∂p.law
    (∀ z ∈ Ω, ∀ w, Tendsto (fun n => composeMaps φ n w z) atTop (𝓝 (Y w))) ∧
    Measurable Y ∧ (∀ w, Y w ∈ Ω) ∧ 0 < χ ∧
    ∃ R : ℝ, Tendsto (fun n : ℕ => entropyOf p (originalLabel φ Ω n) / n) atTop (𝓝 R) ∧
      Ball.Hausdorff (p.law.map Y) (min d (R / χ))

def Quotients (Ω : Set ℂ) (φ : A → ℂ → ℂ) (a : A → ℝ) (b : A → ℂ) (p : Process A) : Prop :=
  let maps (V : Submodule ℝ ℂ) (i : A) : Function.End (ℂ ⧸ V) :=
    fun x => a i • x + V.mkQ (b i)
  let R := fun V => rateOf (maps V) p
  (∀ V, Tendsto (fun n : ℕ => entropyOf p (productLabel (maps V) n) / n) atTop (𝓝 (R V))) ∧
  R ⊤ = 0 ∧
  Tendsto (fun n : ℕ => entropyOf p (originalLabel φ Ω n) / n) atTop (𝓝 (R ⊥)) ∧
  ∀ o ∈ Ω,
    let Y (w : Path A) := limUnder atTop (fun n : ℕ => composeMaps φ n w o)
    let χ := ∫ w, -Real.log ‖deriv (φ (w 0)) (Y (shift 1 w))‖ / Real.log 2 ∂p.law
    (∀ z ∈ Ω, ∀ w, Tendsto (fun n => composeMaps φ n w z) atTop (𝓝 (Y w))) ∧
    Measurable Y ∧ (∀ w, Y w ∈ Ω) ∧ 0 < χ ∧
    ∃ D : ℝ, Ball.Hausdorff (p.law.map Y) D ∧
      IsLeast (range (fun V : Submodule ℝ ℂ => (Module.finrank ℝ V : ℝ) + R V / χ)) D

theorem stationary (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (φ i) Ω) (inj : ∀ i, InjOn (φ i) Ω)
    (compact : ∀ i, IsCompact (closure (φ i '' Ω))) (sub : ∀ i, closure (φ i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ z ∈ Ω, ∀ i, φ i z = z)
    (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (stat : ∀ j : ℤ, μ.map (shift j) = μ)
    (cut : (μ.prod μ).map (splice 0) ≪ μ)
    (positive : ∀ i : A, 0 < μ.real {w | w 0 = i}) :
    let p : Process A := ⟨μ,inferInstance,stat,cut⟩
    ((¬ AllReal Ω φ ∧ Capped Ω φ p 2) ∨
      (InvariantCurve Ω (range φ) ∧ Capped Ω φ p 1) ∨
      ∃ r : RealModel Ω φ, affineSpan ℝ (range r.centres) = ⊤ ∧
        Quotients Ω φ r.a (displacement r) p) ∧
    (InvariantCurve Ω (range φ) → AllReal Ω φ) ∧
    (FullReal Ω φ → AllReal Ω φ ∧ ¬ InvariantCurve Ω (range φ)) ∧
    ∀ (h : ℂ → ℂ), AnalyticOnNhd ℂ h Ω → InjOn h Ω → ∀ (a : A → ℝ) (b : A → ℂ),
      (∀ i, ∀ z ∈ Ω, h (φ i z) = (a i:ℂ)*h z + b i) →
        Quotients Ω φ a b p := by
  exact CutOverlaps.Domain.stationary op conn hol inj compact sub moves
    ⟨μ,inferInstance,stat,cut⟩ positive

#check RealMultipliers.OpenFamily.real_multipliers
#print RealMultipliers.InvariantCurve
#print RealMultipliers.FiniteLineCurve
#print RealMultipliers.AllReal
#print RealMultipliers.RealModel
#print originalLabel
#print productLabel
#print Ball.Hausdorff
#print axioms RealMultipliers.OpenFamily.real_multipliers
#print axioms stationary

end DomainCheck
