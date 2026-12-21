import CutOverlaps.SignalMarginal
import CutOverlaps.SignalVector

/-! Product rule for all the test events in a given row. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal.Copies
open Cells

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Cells Ω} [Fintype J] (q : Copies μ X J)

def every (E : J → Set Ω) : Set (Ω × (J → Ω)) := Prod.snd ⁻¹' (univ.pi E : Set (J → Ω))

omit [Fintype J] [MeasurableSpace Ω] in
theorem mem_every {E : J → Set Ω} {z : Ω × (J → Ω)} :
    z ∈ every E ↔ ∀ i, get i z ∈ E i := mem_univ_pi

theorem all_mass (x : Ω) (E : J → Set Ω) :
    q.law.real (Prod.fst ⁻¹' X.atPoint x ∩ every E) =
      μ.real (X.atPoint x) * ∏ i, (q.draw (X.atPoint x) i).real (E i) := by
  have mem : X.atPoint x ∈ X.parts := X.finite.mem_toFinset.mpr (mem_range_self x)
  letI := q.draw_prob _ mem
  change q.law.real (X.atPoint x ×ˢ univ.pi E) = _
  rw [measureReal_def,q.rectangle_row _ mem,trial,Measure.pi_pi,ENNReal.toReal_mul,
    ENNReal.toReal_prod]
  rfl

theorem single_mass (x : Ω) (i : J) {E : Set Ω} (me : MeasurableSet E) :
    q.law.real (Prod.fst ⁻¹' X.atPoint x ∩ get i ⁻¹' E) =
      μ.real (X.atPoint x) * (q.draw (X.atPoint x) i).real E := by
  have mem : X.atPoint x ∈ X.parts := X.finite.mem_toFinset.mpr (mem_range_self x)
  change q.law.real (X.atPoint x ×ˢ (Function.eval i ⁻¹' E)) = _
  rw [measureReal_def,q.one_row _ mem i me,←q.row_site _ mem,ENNReal.toReal_mul]
  rfl

theorem base_mass (z : Ω × (J → Ω)) :
    q.law.real ((base J X).atPoint z) = μ.real (X.atPoint z.1) :=
  q.origin.measureReal_preimage (X.meas _).nullMeasurableSet

variable [IsProbabilityMeasure μ]

def allRead (O : J → Cells Ω) (R : Cells Ω) :=
  vector q.law (fun i => one i (O i)) (base J R)

theorem readings (O : J → Cells Ω) (R : Cells Ω) (z : Ω × (J → Ω)) :
    (q.allRead O R).atPoint z = every (fun i => (O i).atPoint (get i z)) := by
  ext y
  rw [allRead,vector_read,mem_every]
  rfl

theorem conditional_product (O : J → Cells Ω) (R : Cells Ω) (z : Ω × (J → Ω))
    (pos : 0 < q.law.real ((base J X).atPoint z)) :
    chance q.law (q.allRead O R) (base J X) z =
      ∏ i, chance q.law (one i (O i)) (base J X) z := by
  rw [q.base_mass] at pos
  simp only [chance,fraction,q.base_mass]
  rw [q.readings]
  change q.law.real (Prod.fst ⁻¹' X.atPoint z.1 ∩ _) / _ = _
  rw [q.all_mass,mul_div_cancel_left₀ _ pos.ne']
  refine Finset.prod_congr rfl fun i _ => ?_
  change _ = q.law.real (Prod.fst ⁻¹' X.atPoint z.1 ∩ get i ⁻¹' (O i).atPoint (get i z)) / _
  rw [q.single_mass _ i ((O i).meas _),mul_div_cancel_left₀ _ pos.ne']

end CutOverlaps.Signal.Copies
