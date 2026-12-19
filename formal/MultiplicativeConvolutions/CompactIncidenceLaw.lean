import MultiplicativeConvolutions.CompactFiberSelection
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The actual probability joint law, carried by the selected compact incidence.
Its first marginal is exactly the original law normalized on the positive base. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactIncidenceLaw
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
open MultiplicativeConvolutions.CompactFiberSelection
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MetricSpace Y]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [Nonempty Y]

theorem normalized_joint_law (ν : Measure X) [IsFiniteMeasure ν] (L : Set (X×Y)) (hL : IsCompact L)
    (hpos : ν (Prod.fst '' L)≠0) :
    ∃ f : (Prod.fst '' L)→Y,∃ lam : Measure (X×Y),Measurable f ∧ (∀ x,(x.val,f x)∈L) ∧
      IsProbabilityMeasure lam ∧ (∀ᵐ z ∂lam,z∈L) ∧
      lam.map Prod.fst=(ν (Prod.fst '' L))⁻¹ • ν.restrict (Prod.fst '' L) ∧
      lam=((ν (Prod.fst '' L))⁻¹ • ν.comap ((↑) : (Prod.fst '' L)→X)).map (fun x=>(x.val,f x)) := by
  let B := Prod.fst '' L
  have hB : MeasurableSet B := (hL.image continuous_fst).isClosed.measurableSet
  obtain ⟨f,hf,hfL⟩ := exists_measurable_section L hL
  let m : Measure B := (ν B)⁻¹ • ν.comap ((↑) : B→X)
  let F (x : B) := (x.val,f x)
  have hF : Measurable F := measurable_subtype_coe.prodMk hf
  have hmap : (m.map F).map Prod.fst=(ν B)⁻¹ • ν.restrict B := by
    rw [Measure.map_map measurable_fst hF]
    change ((ν B)⁻¹ • ν.comap ((↑) : B→X)).map ((↑) : B→X)=_
    rw [Measure.map_smul,map_comap_subtype_coe hB]
  have hposB : ν B≠0 := hpos
  have htotal := congrArg (fun μ : Measure X=>μ univ) hmap
  have hOne : IsProbabilityMeasure (m.map F) := by
    constructor
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,Measure.smul_apply,
      smul_eq_mul,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hposB (measure_ne_top ν B)] using htotal
  exact ⟨f,m.map F,hf,hfL,hOne,(ae_map_iff hF.aemeasurable hL.isClosed.measurableSet).mpr
    (Eventually.of_forall hfL),hmap,rfl⟩

end MultiplicativeConvolutions.CompactIncidenceLaw
