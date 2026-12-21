import CutOverlaps.PositiveDimension

/-! Positive Hausdorff dimension on the interval, from the
original maps alone. The realization is chosen before the law
and can be taken inside any prescribed neighborhood. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Lift

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {f : A → ℝ → ℝ} {I Ω : Set ℝ}

theorem real_intrinsic (compact : IsCompact I) (interval : Convex ℝ I)
    (inter : (interior I).Nonempty) (inv : ∀ i, MapsTo (f i) I I)
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) I)
    (bound : ∀ i, ∀ x ∈ I, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1)
    (openΩ : IsOpen Ω) (sub : I ⊆ Ω) :
    ∃ r : Realized f I Unit, Enclosure r ∧ r.outer ⊆ Ω ∧
      ∀ p : Process A, p.Positive → r.Intrinsic p := by
  obtain ⟨r,e,inside⟩ := real_enclosure compact interval inter inv smooth bound openΩ sub
  refine ⟨r,e,inside,fun p hp =>
    r.intrinsic p hp compact (inter.mono interior_subset) inv smooth ?_⟩
  exact fun i x hx => by rw [Real.norm_eq_abs]; exact (bound i x hx).2

theorem unit_intrinsic (inv : ∀ i, MapsTo (f i) (Icc 0 1) (Icc 0 1))
    (smooth : ∀ i, AnalyticOnNhd ℝ (f i) (Icc 0 1))
    (bound : ∀ i, ∀ x ∈ Icc 0 1, 0 < |deriv (f i) x| ∧ |deriv (f i) x| < 1) :
    ∃ r : Realized f (Icc 0 1) Unit, Enclosure r ∧
      ∀ p : Process A, p.Positive → r.Intrinsic p := by
  obtain ⟨r,e,_,law⟩ := real_intrinsic isCompact_Icc (convex_Icc _ _)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one)
    inv smooth bound isOpen_univ (subset_univ _)
  exact ⟨r,e,law⟩

end CutOverlaps.Components.Realized
