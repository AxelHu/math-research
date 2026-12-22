import CutOverlaps.GroupGainPair
import Mathlib.Probability.UniformOn

/-! Independent samples indexed by a finite interval. Cutting at the
same deterministic index in both the visible and the hidden arrays
will identify the entropy of a joined sample exactly. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain
open ProbabilityTheory

variable {X Y : Type*}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]

abbrev copies (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

omit [MeasurableSingletonClass X] [Finite X] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem pull_mean {π : X → Y} (mp : MeasurePreserving π μ ν) (f : Y → ℝ) :
    (∫ x, f (π x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← integral_map mp.measurable.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, mp.map_eq]

def append {X : Type*} {m n : ℕ} (z : (Fin m → X) × (Fin n → X)) : Fin (m+n) → X :=
  Fin.append z.1 z.2

theorem append_preserving (m n : ℕ) :
    MeasurePreserving append ((copies μ m).prod (copies μ n)) (copies μ (m+n)) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun y => ?_⟩
  let a (i : Fin m) := y (Fin.castAdd n i)
  let b (i : Fin n) := y (Fin.natAdd m i)
  have pre : (append : (Fin m → X) × (Fin n → X) → _) ⁻¹' {y} = {a} ×ˢ {b} := by
    ext ⟨x,z⟩
    change Fin.append x z = y ↔ x = a ∧ z = b
    constructor
    · intro e
      constructor
      · funext i
        exact (Fin.append_left x z i).symm.trans (congrFun e _)
      · funext i
        exact (Fin.append_right x z i).symm.trans (congrFun e _)
    · rintro ⟨rfl,rfl⟩
      exact Fin.append_castAdd_natAdd
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    pre,Measure.prod_prod,Measure.pi_singleton,Measure.pi_singleton,Measure.pi_singleton,
    Fin.prod_univ_add (fun i => μ {y i})]

theorem one_preserving :
    MeasurePreserving (fun x (_ : Fin 1) => x) μ (copies μ 1) := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton fun y => ?_⟩
  have pre : (fun x (_ : Fin 1) => x) ⁻¹' {y} = {y 0} := by
    ext x
    change (fun _ : Fin 1 => x) = y ↔ x = y 0
    constructor
    · intro h
      exact congrFun h 0
    · rintro rfl
      funext i
      rw [Subsingleton.elim i 0]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    pre,Measure.pi_singleton]
  simp

abbrev coin : Measure Bool := uniformOn univ

theorem coin_mass (b : Bool) : coin.real {b} = 1 / 2 := by
  rw [measureReal_def,coin,uniformOn_univ]
  norm_num

theorem coin_mean (f : Bool → ℝ) :
    (∫ b, f b ∂coin) = (f false + f true) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [coin_mass,smul_eq_mul,Fintype.sum_bool]
  ring

end CutOverlaps.GroupGain
