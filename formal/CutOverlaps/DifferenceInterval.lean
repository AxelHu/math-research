import CutOverlaps.DifferenceReal

/-! At the level of the interval theorem, ordinary reports
are now consequences of the finite angular experiment. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Lift Angles

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I : Set ℝ}
    (r : Realized f I Unit) (e : Enclosure r)
    (compact : IsCompact I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x)
    (p : Process A) (hp : p.Positive)

include e compact inter inv moves hp

theorem after_real_angles (thin : r.observation.ratio p < 1)
    (sampling : FiniteAngles p r.observation (modulus ℝ)) :
    ExpReports r.system.inner p (r.observation.projectionEntropy p) ∧
    (r.Closing → rateOf r.system.inner p = r.observation.projectionEntropy p) := by
  have reports := e.original compact inter inv moves p hp thin sampling
  obtain ⟨exp,control⟩ := e.comparison compact inter inv moves p hp thin sampling reports
  exact ⟨exp,fun close => le_antisymm (control close) (r.observation.projection_bounds p).2⟩

theorem angular_interval (inputs : r.observation.ratio p < 1 →
    FiniteAngles p r.observation (modulus ℝ) ∧ r.Closing) :
    r.IntervalFormula p := by
  apply r.enclosed_dimension e compact inter inv moves p hp
  intro thin
  obtain ⟨sampling,close⟩ := inputs thin
  exact ⟨sampling,e.original compact inter inv moves p hp thin sampling,close⟩

end CutOverlaps.Components.Realized
