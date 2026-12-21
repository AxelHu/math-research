import CutOverlaps.TraceAngles

/-! The real formula refers exclusively to the original maps
and the real process. The reports and the first-return test in
the subcritical branch may use a single complex enlargement. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {g : A → ℝ → ℝ} {I : Set ℝ}

def IntervalFormula (r : Realized g I Unit) (p : Process A) : Prop :=
    0 < r.observation.lyapunov p ∧
    0 ≤ r.observation.projectionEntropy p ∧
    r.observation.projectionEntropy p ≤ rateOf r.system.inner p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop
      (𝓝 (rateOf r.system.inner p)) ∧
    r.observation.ratio p = min 1
      (rateOf r.system.inner p / r.observation.lyapunov p) ∧
    UniformProfile p r.observation.coding
      (min 1 (rateOf r.system.inner p / r.observation.lyapunov p)) ∧
    Tendsto (fun L : ℕ => entropyOf p (r.observation.coding.cell 0 L) / L) atTop
      (𝓝 (min 1 (rateOf r.system.inner p / r.observation.lyapunov p))) ∧
    Tendsto (fun L : ℕ => ∫ x, |bits (p.law.real ((r.observation.coding.cell 0 L).atPoint x)) / L -
      min 1 (rateOf r.system.inner p / r.observation.lyapunov p)| ∂p.law)
      atTop (𝓝 0) ∧
    (∀ᵐ x ∂p.law, Tendsto (fun L : ℕ =>
      bits (p.law.real ((r.observation.coding.cell 0 L).atPoint x)) / L) atTop
        (𝓝 (min 1 (rateOf r.system.inner p / r.observation.lyapunov p)))) ∧
    Ball.Hausdorff (r.observation.imageLaw p)
      (min 1 (rateOf r.system.inner p / r.observation.lyapunov p))

theorem interval_formula (r : Realized g I Unit) (p : Process A)
    (d : Distortion.Data g I) (live : I.Nonempty)
    (eq : r.observation.ratio p = min 1 (rateOf r.system.inner p / r.observation.lyapunov p)) :
    r.IntervalFormula p := by
  have h := r.observation.projection_bounds p
  refine ⟨r.observation.lyapunov_positive d live r.contains p,h.1,h.2,r.rate p,eq,?_⟩
  rw [←eq]
  exact ⟨r.observation.entropy_profile d live r.contains p,
    r.observation.grid_limit d live r.contains p,
    r.observation.information_limit d live r.contains p,
    r.observation.almost_grid d live r.contains p,
    r.observation.image_hausdorff d live r.contains p⟩

end CutOverlaps.Components.Realized

namespace CutOverlaps.Lift
open Components Geometric Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {g : A → ℂ → ℂ}
    {I : Set ℝ} {J : Set ℂ} {r : Realized f I Unit} {q : Realized g J Unit}

def Inputs (r : Realized f I Unit) (q : Realized g J Unit) (p : Process A) : Prop :=
  FiniteAngles p r.observation (modulus ℝ) ∧
  OrdinaryReports q.system.inner p (r.observation.projectionEntropy p) ∧
  ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧
    SectionLaw q.system.extension B c₀ ℓ

theorem Aligned.identify (h : Aligned r q) (df : Distortion.Data f I)
    (dg : Distortion.Data g (line I)) (p : Process A) :
    q.Subcritical (modulus ℂ) p ↔ Inputs r q p := by
  rw [Realized.Subcritical,Inputs,h.angles,h.entropy df dg]

theorem Aligned.formula (h : Aligned r q) (df : Distortion.Data f I)
    (dg : Distortion.Data g (line I)) (p : Process A) (law : q.Formula p 1) :
    r.IntervalFormula p := by
  have eq := law.2.2.2.2.1
  rw [h.ratio df dg,h.rate,h.lyapunov] at eq
  exact r.interval_formula p df (h.nontrivial.mono interior_subset) eq

end CutOverlaps.Lift
