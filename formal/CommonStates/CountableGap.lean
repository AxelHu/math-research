import CommonStates.Domination

/-!
# Restoring countably valued coordinates

There is no requirement on the conditional probability of the missing
word. Its law can be singular over a parameter and words may be forbidden.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v w z

variable {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]


namespace Joint

variable [Countable S]

theorem count_right (r : Measure (X × S)) : r ≪ r.fst.prod Measure.count := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  have h : ∀ᵐ x ∂r.fst, ∀ s : S, (x, s) ∉ E := by
    filter_upwards [(Measure.measure_prod_null hE).mp hz] with x hx
    rw [← Measure.ae_count_iff]
    rw [ae_iff]
    simpa only [not_not] using (show Measure.count (Prod.mk x ⁻¹' E) = 0 from hx)
  have hh : ∀ᵐ z ∂r, z ∉ E := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h] with z hz
    exact hz z.2
  simpa only [not_not] using ae_iff.mp hh

theorem count_left (r : Measure (S × Y)) [IsFiniteMeasure r] :
    r ≪ Measure.count.prod r.snd := by
  have h := (count_right (r.map Prod.swap)).map measurable_swap
  rw [Measure.prod_swap, Measure.map_map measurable_swap measurable_swap] at h
  have hf : (r.map Prod.swap).fst = r.snd := by
    unfold Measure.fst Measure.snd
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  rw [hf, show Prod.swap ∘ Prod.swap = (id : S × Y → S × Y) from rfl, Measure.map_id] at h
  exact h

/-- An arbitrary countable gap may be restored, without choosing
conditional probabilities for any of its letters. -/
theorem restore {r : Measure (X × S × Y)}
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (hr : r.map (Prod.map id Prod.snd) ≪ μ.prod ν) :
    r ≪ μ.prod (Measure.count.prod ν) := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  have h : ∀ᵐ x ∂μ, ∀ s : S, ν {y | (x, s, y) ∈ E} = 0 := by
    filter_upwards [(Measure.measure_prod_null hE).mp hz] with x hx
    exact Measure.ae_count_iff.mp
      ((Measure.measure_prod_null (measurable_prodMk_left hE)).mp hx)
  have hall : ∀ᵐ z ∂(μ.prod ν), ∀ s : S, (z.1, s, z.2) ∉ E := by
    apply ae_all_iff.mpr
    intro s
    rw [ae_iff]
    simp only [not_not]
    have hs : Measurable (fun z : X × Y => (z.1, s, z.2)) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    apply (Measure.measure_prod_null (hs hE)).mpr
    filter_upwards [h] with x hx
    exact hx s
  have hh : ∀ᵐ z ∂r, z ∉ E := by
    filter_upwards [ae_of_ae_map (measurable_id.prodMap measurable_snd).aemeasurable
      (hr.ae_le hall)] with z hz
    exact hz z.2.1
  simpa only [not_not] using ae_iff.mp hh

end Joint

end CommonStates
