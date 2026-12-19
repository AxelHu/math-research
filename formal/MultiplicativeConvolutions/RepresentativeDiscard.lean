import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! Pointwise state-dependent exceptional sets are controlled by a
finite union before applying domination of the resampled representative
law. Neither an independent state nor a measurable choice of an event
for infinitely many states is required. -/
noncomputable section
namespace MultiplicativeConvolutions.RepresentativeDiscard
open MeasureTheory Set Filter
open scoped Classical ENNReal
variable {X Y Ω V : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
def condition (P : Measure X) (A : Set X) := (P A)⁻¹ • P.restrict A

theorem condition_probability (P : Measure X) [IsFiniteMeasure P] (A : Set X) (h : P A≠0) :
    IsProbabilityMeasure (condition P A) := by
  constructor
  rw [condition,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

theorem representatives_dominate (P : Measure X) [IsFiniteMeasure P] (A : Set X) (f : X→Y)
    (Q : Measure Ω) [SFinite Q] (hf : Measurable f) :
    ((condition P A).map f).prod Q ≤ (P A)⁻¹ • ((P.map f).prod Q) := by
  rw [condition,Measure.map_smul,Measure.prod_smul_left]
  apply Measure.le_iff.mpr;intro B hB
  rw [Measure.smul_apply,Measure.smul_apply,Measure.prod_apply hB,Measure.prod_apply hB]
  exact mul_le_mul_right (lintegral_mono' (Measure.map_mono Measure.restrict_le_self hf) le_rfl) _

theorem select_finite_bad (P : Measure (Y×Ω)) (R : Measure (Y×Ω)) (c ε : ℝ≥0∞) (hR : R≤c • P)
    (T : Finset V) (bad : V→Set (Y×Ω)) (hbad : ∀ v∈T,P (bad v)≤ε)
    (B : Set (Y×Ω)) (hB : B⊆⋃ v∈T,bad v) : R B≤c*((T.card:ℝ≥0∞)*ε) := by
  calc
    _ ≤ (c • P) B := hR B
    _ = c*P B := Measure.smul_apply ..
    _ ≤ c*P (⋃ v∈T,bad v) := mul_le_mul_right (measure_mono hB) _
    _ ≤ c*(∑ v∈T,P (bad v)) := mul_le_mul_right (measure_biUnion_finset_le T bad) _
    _ ≤ c*((T.card:ℝ≥0∞)*ε) := mul_le_mul_right (by simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum hbad)) _

theorem dependent_state_bad (P : Measure X) [IsFiniteMeasure P] (A : Set X) (f : X→Y) (hf : Measurable f)
    (Q : Measure Ω) [SFinite Q] (T : Finset V) (σ : Y×Ω→V) (hσ : ∀ z,σ z∈T)
    (bad : V→Set (Y×Ω)) (ε : ℝ≥0∞) (hbad : ∀ v∈T,((P.map f).prod Q) (bad v)≤ε) :
    (((condition P A).map f).prod Q) {z | z∈bad (σ z)}≤(P A)⁻¹*((T.card:ℝ≥0∞)*ε) :=
  select_finite_bad _ _ _ _ (representatives_dominate P A f Q hf) T bad hbad _ (fun z hz=>Set.mem_iUnion₂.mpr ⟨σ z,hσ z,hz⟩)

/-- Unlike a selector on the physical point, this still works when
two different overlapping addresses code to exactly the same point
with distinct final states. -/
theorem address_state_bad (P : Measure X) [IsFiniteMeasure P] (A : Set X) (hA : P A≠0)
    (f : X→Y) (hf : Measurable f) (Q : Measure Ω) [SFinite Q] (T : Finset V)
    (σ : X×Ω→V) (hσ : ∀ z,σ z∈T) (bad : V→Set (Y×Ω)) (hm : ∀ v∈T,MeasurableSet (bad v))
    (ε : ℝ≥0∞) (hbad : ∀ v∈T,((P.map f).prod Q) (bad v)≤ε) :
    ((condition P A).prod Q) {z | (f z.1,z.2)∈bad (σ z)}≤(P A)⁻¹*((T.card:ℝ≥0∞)*ε) := by
  let U := ⋃ v∈T,bad v
  let g := Prod.map f (id : Ω→Ω)
  have hU : MeasurableSet U := T.measurableSet_biUnion hm
  have hg : Measurable g := hf.prodMap measurable_id
  haveI := condition_probability P A hA
  have he : ((condition P A).prod Q).map g=((condition P A).map f).prod Q := by
    simpa only [g,Measure.map_id] using (Measure.map_prod_map (condition P A) Q hf (measurable_id : Measurable (id : Ω→Ω))).symm
  have hsub : {z : X×Ω | (f z.1,z.2)∈bad (σ z)}⊆g ⁻¹' U := fun z hz=>Set.mem_iUnion₂.mpr ⟨σ z,hσ z,hz⟩
  refine (measure_mono hsub).trans ?_
  rw [←Measure.map_apply hg hU,he]
  exact select_finite_bad _ _ _ _ (representatives_dominate P A f Q hf) T bad hbad U Subset.rfl
end MultiplicativeConvolutions.RepresentativeDiscard
