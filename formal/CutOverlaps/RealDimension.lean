import CutOverlaps.EnclosedLift

/-! Interval theorem with purely real comparison data.
The first two inputs use the original interval, including
any endpoint contacts. Only the deterministic first-return
input may use a slightly larger real interval. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Lift Angles Geometric

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I Ω : Set ℝ}

def RealInputs (r : Realized f I Unit) (p : Process A) : Prop :=
  FiniteAngles p r.observation (modulus ℝ) ∧
  IntervalReports f I p (r.observation.projectionEntropy p) ∧
  r.Closing

theorem enclosed_dimension (r : Realized f I Unit) (e : Enclosure r)
    (compact : IsCompact I) (inter : (interior I).Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x)
    (p : Process A) (hp : p.Positive)
    (inputs : r.observation.ratio p < 1 → r.RealInputs p) :
    r.IntervalFormula p := by
  have live := inter.mono interior_subset
  obtain ⟨d⟩ := Distortion.analytic r.system compact (r.contains.trans r.system.sub)
    inv e.analytic (fun a x hx => by rw [Real.norm_eq_abs]; exact (e.slope a x hx).2)
  have cap : r.observation.ratio p ≤ 1 := by
    simpa using r.observation.ratio_cap d live r.contains p
  have pos := r.observation.lyapunov_positive d live r.contains p
  have le : r.observation.ratio p ≤ rateOf r.system.inner p / r.observation.lyapunov p :=
    div_le_div_of_nonneg_right (r.observation.projection_bounds p).2 pos.le
  apply r.interval_formula p d live
  refine le_antisymm (le_min cap le) ?_
  rcases cap.eq_or_lt with full | thin
  · exact (min_le_left _ _).trans_eq full.symm
  obtain ⟨sampling,reports,close⟩ := inputs thin
  have high := (e.comparison compact inter inv moves p hp thin sampling reports).2 close
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right high pos.le)

theorem real_dimension (compact : IsCompact I) (interval : Convex ℝ I)
    (inter : (interior I).Nonempty) (inv : ∀ a, MapsTo (f a) I I)
    (smooth : ∀ a, AnalyticOnNhd ℝ (f a) I)
    (bound : ∀ a, ∀ x ∈ I, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1)
    (moves : ¬ ∃ x ∈ I, ∀ a, f a x = x) (openΩ : IsOpen Ω) (sub : I ⊆ Ω) :
    ∃ r : Realized f I Unit, Enclosure r ∧ r.outer ⊆ Ω ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 1 → r.RealInputs p) →
        r.IntervalFormula p := by
  obtain ⟨r,e,inside⟩ := real_enclosure compact interval inter inv smooth bound openΩ sub
  exact ⟨r,e,inside,r.enclosed_dimension e compact inter inv moves⟩

theorem real_unit_dimension (inv : ∀ a, MapsTo (f a) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ a, AnalyticOnNhd ℝ (f a) (Icc 0 1))
    (bound : ∀ a, ∀ x ∈ Icc 0 1, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1)
    (moves : ¬ ∃ x ∈ Icc 0 1, ∀ a, f a x = x) :
    ∃ r : Realized f (Icc 0 1) Unit, Enclosure r ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 1 → r.RealInputs p) →
        r.IntervalFormula p := by
  obtain ⟨r,e,_,law⟩ := real_dimension isCompact_Icc (convex_Icc _ _)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one) inv smooth bound moves
    isOpen_univ (subset_univ _)
  exact ⟨r,e,law⟩

end CutOverlaps.Components.Realized
