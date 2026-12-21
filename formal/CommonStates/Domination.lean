import CommonStates.Product
import Mathlib.Probability.ConditionalProbability

/-!
# Removing reference marginals

Any finite joint measure dominated by a product is absolutely continuous
with respect to the product of its own marginals. Thus the cut condition
persists under arbitrary conditioning and separate observations.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v w z

variable {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]


namespace Joint

variable {p : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}

theorem replace_left [SFinite ν] (h : p ≪ μ.prod ν) : p ≪ p.fst.prod ν := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  let A := {x | ν (Prod.mk x ⁻¹' E) = 0}
  have hA : MeasurableSet A :=
    (measurable_measure_prodMk_left hE) (measurableSet_singleton 0)
  have hbad : p (Prod.fst ⁻¹' Aᶜ) = 0 := by
    rw [← Measure.fst_apply hA.compl]
    exact ae_iff.mp ((Measure.measure_prod_null hE).mp hz)
  have hgood : p (E ∩ Prod.fst ⁻¹' A) = 0 := by
    apply h
    apply (Measure.measure_prod_null (hE.inter (measurable_fst hA))).mpr
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ A
    · exact measure_mono_null (fun y hy => hy.1) hx
    · exact measure_mono_null
        (show Prod.mk x ⁻¹' (E ∩ Prod.fst ⁻¹' A) ⊆ ∅ from
          fun _ hy => False.elim (hx hy.2)) (measure_empty : ν ∅ = 0)
  apply measure_mono_null _ (measure_union_null hgood hbad)
  intro z hz
  by_cases h₁ : z.1 ∈ A
  · exact Or.inl ⟨hz, h₁⟩
  · exact Or.inr h₁

theorem replace_right [SFinite μ] [SFinite ν] [SFinite p]
    (h : p ≪ μ.prod ν) : p ≪ μ.prod p.snd := by
  have hswap := h.map measurable_swap
  rw [Measure.prod_swap] at hswap
  have h' := (replace_left hswap).map measurable_swap
  rw [Measure.prod_swap, Measure.map_map measurable_swap measurable_swap] at h'
  have hf : (p.map Prod.swap).fst = p.snd := by
    unfold Measure.fst Measure.snd
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  rw [hf, show Prod.swap ∘ Prod.swap = (id : X × Y → X × Y) from rfl, Measure.map_id] at h'
  exact h'

theorem from_product [SFinite ν] [SFinite p] (h : p ≪ μ.prod ν) :
    p ≪ p.fst.prod p.snd :=
  replace_right (replace_left h)

theorem after_conditioning [IsProbabilityMeasure p] (h : p ≪ p.fst.prod p.snd)
    (E : Set (X × Y)) :
    (cond p E) ≪ (cond p E).fst.prod (cond p E).snd :=
  from_product (cond_absolutelyContinuous.trans h)

theorem after_observation [IsFiniteMeasure p] (h : p ≪ p.fst.prod p.snd)
    {f : X → S} {g : Y → T} (hf : Measurable f) (hg : Measurable g) :
    p.map (Prod.map f g) ≪
      (p.map (Prod.map f g)).fst.prod (p.map (Prod.map f g)).snd := by
  have hh := h.map (hf.prodMap hg)
  rw [← Measure.map_prod_map _ _ hf hg] at hh
  exact from_product hh

end Joint

end CommonStates
