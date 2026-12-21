import CutOverlaps.CutSymmetry

/-! Preserve the atom identity on an event closed
under one-coordinate exchanges. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary.Narrow

variable {Ω : Type*} [MeasurableSpace Ω]

def weight (μ : Measure Ω) (C : Set Ω) (x : Ω) := (μ.restrict C).real {x}

theorem restricted [MeasurableSingletonClass Ω] (μ : Measure Ω) (C : Set Ω) (x : Ω) :
    weight μ C x = if x ∈ C then μ.real {x} else 0 := by
  rw [weight,measureReal_def,Measure.restrict_apply (MeasurableSet.singleton x)]
  by_cases hx : x ∈ C
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hx),if_pos hx]
    rfl
  rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hx),if_neg hx,
    measure_empty,ENNReal.toReal_zero]

theorem two [MeasurableSingletonClass Ω] (μ : Measure Ω) (C : Set Ω) (x y : Ω) :
    weight μ C x * weight μ C y =
      if x ∈ C ∧ y ∈ C then μ.real {x} * μ.real {y} else 0 := by
  rw [restricted,restricted]
  by_cases a : x ∈ C <;> by_cases b : y ∈ C <;> simp [a,b]

variable {E : Type*} {m : ℕ} (p : Fin m → Law E)

def rectangle (C : Set (Samples p)) :=
  ∀ i, ∀ x ∈ C, ∀ y ∈ C, replace p i x y ∈ C

theorem internal {C : Set (Samples p)} (ok : rectangle p C)
    (i : Fin m) (x y : Samples p) :
    weight (copies p) C (replace p i x y) * weight (copies p) C (replace p i y x) =
      weight (copies p) C x * weight (copies p) C y := by
  have eq : replace p i x y ∈ C ∧ replace p i y x ∈ C ↔ x ∈ C ∧ y ∈ C := by
    refine ⟨fun h => ?_,fun h => ⟨ok i _ h.1 _ h.2,ok i _ h.2 _ h.1⟩⟩
    exact ⟨recover p i x y ▸ ok i _ h.1 _ h.2,recover p i y x ▸ ok i _ h.2 _ h.1⟩
  simp only [two,eq,preserve]

end CutOverlaps.Dictionary.Narrow
