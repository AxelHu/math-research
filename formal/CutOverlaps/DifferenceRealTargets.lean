import CutOverlaps.DifferenceComplexTargets

/-! Real-analytic systems, including boundary contacts.
Ordinary reports and complex return counts are absent from
the inputs. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Lift Angles Geometric

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I Ω : Set ℝ}

theorem real_angular (compact : IsCompact I) (interval : Convex ℝ I)
    (inter : (interior I).Nonempty) (inv : ∀ a, MapsTo (f a) I I)
    (smooth : ∀ a, AnalyticOnNhd ℝ (f a) I)
    (bound : ∀ a, ∀ x ∈ I, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1)
    (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x) (openΩ : IsOpen Ω) (sub : I ⊆ Ω) :
    ∃ r : Realized f I Unit, Enclosure r ∧ r.outer ⊆ Ω ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 1 → FiniteAngles p r.observation (modulus ℝ) ∧ r.Closing) →
        r.IntervalFormula p := by
  obtain ⟨r,e,inside⟩ := real_enclosure compact interval inter inv smooth bound openΩ sub
  exact ⟨r,e,inside,r.angular_interval e compact inter inv moves⟩

theorem real_unit_angular (inv : ∀ a, MapsTo (f a) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ a, AnalyticOnNhd ℝ (f a) (Icc 0 1))
    (bound : ∀ a, ∀ x ∈ Icc 0 1, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1)
    (moves : ¬ ∃ x ∈ Icc 0 1, ∀ a, f a x = x) :
    ∃ r : Realized f (Icc 0 1) Unit, Enclosure r ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 1 → FiniteAngles p r.observation (modulus ℝ) ∧ r.Closing) →
        r.IntervalFormula p := by
  obtain ⟨r,e,_,law⟩ := real_angular isCompact_Icc (convex_Icc _ _)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one) inv smooth bound moves
    isOpen_univ (subset_univ _)
  exact ⟨r,e,law⟩

end CutOverlaps.Components.Realized
