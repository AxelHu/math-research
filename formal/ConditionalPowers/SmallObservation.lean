import ConditionalPowers.UpperCharts
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
namespace ConditionalPowers.SmallObservation
open FibreMeasure CoveredSlope Coarea BoxFibreCounts MassPacking
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- An absolutely continuous locally Lipschitz observation cannot have a
nonzero exact source of smaller dimension, including zero-dimensional targets.
This rules out an extra rank/dimension hypothesis in the transfer lemma. -/
theorem zero {k : ℕ} {ι : Type*} [Countable ι] (μ : Measure X) [IsFiniteMeasure μ] (f : X→Fin k→ℝ)
    (hf : Measurable f) (U : ι→Set X) (hfull : ∀ᵐ z ∂μ,z∈⋃ i,U i)
    (hL : ∀ i,∃ L:ℝ≥0,LipschitzOnWith L f (U i))
    {t : ℝ} (he : exactLocal μ t) (ht : t<k) (hac : μ.map f ≪ volume) : μ.map f = 0 := by
  obtain ⟨S,C,hS,hfullS,hcov,hcost⟩ := source_covers_of_exact μ he ht
  let W := fun p : ℕ×ι => S p.1 ∩ U p.2
  have hn (p : ℕ×ι) : ∀ᵐ y ∂(volume:Measure (Fin k→ℝ)), fibre (W p) f y=∅ := by
    obtain ⟨L,hl⟩ := hL p.2
    have h := ae_fibre_cover_budget (s:=W p) (d:=0) (hl.mono inter_subset_right) (C p.1)
      (fun n => inter_subset_left.trans (hcov p.1 n)) (by simpa only [zero_add] using hcost p.1)
    filter_upwards [h] with y ⟨D,hD,hfin⟩
    have hf' : (∑' n, ((D n).card:ℝ≥0∞)) ≠ ⊤ := by simpa using hfin
    obtain ⟨n,hn⟩ := ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top hf').eventually_lt_const (zero_lt_one : (0:ℝ≥0∞)<1)).exists
    have h0 : (D n).card < 1 := by exact_mod_cast hn
    have hd : D n=∅ := Finset.card_eq_zero.mp (by omega)
    apply subset_empty_iff.mp
    simpa [hd] using hD n
  have hall := ae_of_ae_map hf.aemeasurable (hac (ae_all_iff.mpr hn))
  have hfalse : ∀ᵐ x ∂μ,False := by
    filter_upwards [hfullS,hfull,hall] with x ⟨n,hx⟩ hi hh
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hi
    have hin : x∈fibre (W (n,i)) f (f x) := ⟨⟨hx,hxi⟩,rfl⟩
    rw [hh (n,i)] at hin
    exact hin
  have hz : μ=0 := Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse)
  simp [hz]

#print axioms zero
end ConditionalPowers.SmallObservation
