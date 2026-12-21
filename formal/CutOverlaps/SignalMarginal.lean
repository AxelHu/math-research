import CutOverlaps.SignalSites

/-! All spelling reports agree almost surely across the copies.
This identifies each individual candidate observation cost. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Signal.Copies
open Cells

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X R : Cells Ω} [Fintype J] (q : Copies μ X J)

def base (J : Type*) (R : Cells Ω) : Cells (Ω × (J → Ω)) := R.read measurable_fst

def one (i : J) (O : Cells Ω) := O.read (measurable_get i)

theorem equivalent (h : X.refines R) (i : J) :
    ∀ᵐ x ∂q.law, (base J R).atPoint x =ᵐ[q.law] (one i R).atPoint x := by
  filter_upwards [q.aligned i] with x hx
  filter_upwards [q.aligned i] with y hy
  change (y.1 ∈ R.atPoint x.1) = (get i y ∈ R.atPoint (get i x))
  rw [R.stable (h _ hx)]
  apply propext
  constructor
  · intro same
    rw [←R.stable same]
    exact h _ hy
  intro same
  rw [←R.stable same,R.stable (h _ hy)]
  exact R.mem _

variable [IsProbabilityMeasure μ]

theorem marginal (h : X.refines R) (i : J) (O : Cells Ω) :
    entropy q.law univ (one i O) (base J R) = entropy (q.site i) univ O R := by
  have eq := read_entropy (measurable_get i) q.law O R
  rw [(q.coordinate i).map_eq] at eq
  refine Eq.trans ?_ eq
  rw [entropy,entropy,setIntegral_univ,setIntegral_univ]
  apply integral_congr_ae
  filter_upwards [q.equivalent h i] with z same
  have joint := same.inter (Filter.EventuallyEq.rfl (f := (one i O).atPoint z))
  simp only [score,pointCost,pair,univ_inter,measureReal_def]
  rw [measure_congr same,measure_congr joint]
  rfl

theorem single_info (h : X.refines R) (i : J) (O : Cells Ω) :
    cmi q.law (base J X) (one i O) (base J R) = cmi (q.site i) X O R := by
  have ref : (base J X).refines (base J R) := read_refines measurable_fst h
  rw [cmi_symm,cmi_symm _ X,cmi,cmi,Cells.pair_comm (base J R),absorbed ref,
    Cells.pair_comm R X,absorbed h,q.marginal h,
    q.marginal (show X.refines X from fun _ => Subset.rfl)]

end CutOverlaps.Signal.Copies
