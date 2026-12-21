import CutOverlaps.SignalConjunction

/-! Pull the same experiment through every band. Any further
coarsening of the spelling on the enlarged space can be read
on the original one. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal.Copies
open Cells

variable {Ω M J : Type*} [MeasurableSpace Ω] [MetricSpace M]
    {μ : Measure Ω} {X R : Cells Ω} (q : Copies μ X J)
    {O : J → Cells Ω} {F : Ω → M} {β ε s d target : ℝ}

def Stages (O : J → Cells Ω) (R : Cells Ω) (F : Ω → M) (s target d β ε : ℝ) : Prop :=
  ∀ P : Cells Ω, X.refines P → P.refines R → ∀ r : ℝ,
    target < r → r ≤ s → Resolves P F r → q.Checks O P F (r*d/4) β ε

def sectionAt (J : Type*) (x : Ω) : Ω × (J → Ω) := (x,fun _ => x)

omit [MetricSpace M] in
theorem section_measurable (J : Type*) : Measurable (sectionAt (Ω := Ω) J) :=
  measurable_id.prodMk (measurable_pi_lambda _ fun _ => measurable_id)

variable [Fintype J] [IsProbabilityMeasure μ]

theorem bands (test : q.Stages O R F s target d β ε) (nn : 0 ≤ β) :
    Bands q.law (base J X) (q.allRead O R) (base J R) (F ∘ Prod.fst)
      s target d (β^(Fintype.card J)) ε := by
  intro Y left right r start stop precise
  let P := Y.read (section_measurable J)
  have re : ∀ x : Ω, (sectionAt J x).1 = x := fun _ => rfl
  have first : X.refines P := by
    have h := read_refines (section_measurable J) left
    unfold base at h
    rwa [down _ _ re] at h
  have last : P.refines R := by
    have h := read_refines (section_measurable J) right
    unfold base at h
    rwa [down _ _ re] at h
  have bound : Resolves P F r :=
    fun x y hy => precise (sectionAt J x) (sectionAt J y) hy
  have all := q.together (test P first last r start stop bound) nn R
  have eq : base J P = Y := back measurable_fst (section_measurable J) re left
  rwa [eq] at all

end CutOverlaps.Signal.Copies
