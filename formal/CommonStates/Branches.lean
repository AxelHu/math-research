import CommonStates.Domination

/-!
# Conditional changes of the two coordinates

For each branch the updated observations are separate functions of
the old ones. The branch itself may be chosen using the entire sample.
This includes a hidden letter or a stopping rule outside both views.
-/

open MeasureTheory Set Filter

noncomputable section

namespace CommonStates.Joint

universe u v w z

variable {X : Type u} {Y : Type v} {Ω : Type w} {ι : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

theorem through_marginals {p r : Measure (X × Y)} [IsFiniteMeasure p]
    (hr : r ≪ p) (h : r ≪ r.fst.prod r.snd) : r ≪ p.fst.prod p.snd :=
  h.trans ((hr.map measurable_fst).prod (hr.map measurable_snd))

structure Branches (Z Z' : Ω → X × Y) (ι : Type z) where
  domain : ι → Set Ω
  measurable : ∀ i, MeasurableSet (domain i)
  cover : ∀ x, ∃ i, x ∈ domain i
  left : ι → X → X
  right : ι → Y → Y
  mLeft : ∀ i, Measurable (left i)
  mRight : ∀ i, Measurable (right i)
  apply : ∀ i, ∀ x ∈ domain i, Z' x = Prod.map (left i) (right i) (Z x)

variable {Z Z' : Ω → X × Y} {μ : Measure Ω} [IsFiniteMeasure μ]
  (hZ : Measurable Z) (hZ' : Measurable Z') (b : Branches Z Z' ι)

include hZ hZ' b in
theorem branch {ν : Measure Ω} [IsFiniteMeasure ν] (hν : ν ≪ μ)
    (hac : ν.map Z ≪ (μ.map Z).fst.prod (μ.map Z).snd) (i : ι) :
    (ν.restrict (b.domain i)).map Z' ≪ (μ.map Z').fst.prod (μ.map Z').snd := by
  let r := ν.restrict (b.domain i)
  have hr : r ≪ ν := Measure.absolutelyContinuous_restrict
  have hm := ((hr.trans hν).map hZ')
  apply through_marginals hm
  have hrc := (hr.map hZ).trans hac
  let f := Prod.map (b.left i) (b.right i)
  have hf : Measurable f := (b.mLeft i).prodMap (b.mRight i)
  have hmap : r.map Z' = (r.map Z).map f := by
    rw [Measure.map_map hf hZ]
    apply Measure.map_congr
    exact (ae_restrict_mem (b.measurable i)).mono (b.apply i)
  rw [hmap]
  exact after_observation (from_product hrc) (b.mLeft i) (b.mRight i)

include hZ hZ' b in
theorem branches [Countable ι] {ν : Measure Ω} [IsFiniteMeasure ν] (hν : ν ≪ μ)
    (hac : ν.map Z ≪ (μ.map Z).fst.prod (μ.map Z).snd) :
    ν.map Z' ≪ (μ.map Z').fst.prod (μ.map Z').snd := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  have h (i : ι) : ν ((Z' ⁻¹' E) ∩ b.domain i) = 0 := by
    have h₀ := branch hZ hZ' b hν hac i hz
    rwa [Measure.map_apply hZ' hE, Measure.restrict_apply (hZ' hE)] at h₀
  rw [Measure.map_apply hZ' hE]
  apply measure_mono_null _ (measure_iUnion_null h)
  intro x hx
  obtain ⟨i, hi⟩ := b.cover x
  exact mem_iUnion.mpr ⟨i, hx, hi⟩

end CommonStates.Joint
