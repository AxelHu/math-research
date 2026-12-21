import CommonStates.FixedState

/-!
# Two separate observations of the conditioned pair

The maps can take values in arbitrary measurable spaces. In particular
they can record the whole sequence of past and future return words.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v w z

variable {X : Type u} {Y : Type v} {S : Type w} {T : Type z}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace T]


namespace Readout

variable {p : Measure (X × Y)}


theorem induced (p : Measure (X × Y)) [IsProbabilityMeasure p]
    (hp : p ≪ p.fst.prod p.snd) (s : ℕ) (hs : p ((greatest p).level s) ≠ 0)
    {f : X → S} {g : Y → T} (hf : Measurable f) (hg : Measurable g) :
    let w := (cond p ((greatest p).level s)).map (Prod.map f g)
    IsProbabilityMeasure w ∧ w ≪ w.fst.prod w.snd ∧ Trivial w := by
  let r := cond p ((greatest p).level s)
  let w := r.map (Prod.map f g)
  letI : IsProbabilityMeasure r := cond_isProbabilityMeasure hs
  letI : IsProbabilityMeasure w := Measure.isProbabilityMeasure_map (hf.prodMap hg).aemeasurable
  have hr : r ≪ r.fst.prod r.snd := Joint.after_conditioning hp _
  have hw : w ≪ w.fst.prod w.snd := Joint.after_observation hr hf hg
  refine ⟨inferInstance, hw, trivial_of_constant hw ?_⟩
  let b := greatest w
  let a : Readout r ℕ :=
    ⟨b.left ∘ f, b.right ∘ g, b.mLeft.comp hf, b.mRight.comp hg,
      ae_of_ae_map (hf.prodMap hg).aemeasurable b.agree⟩
  obtain ⟨t, ht⟩ := constant_on_state hp s a
  refine ⟨t, (ae_map_iff (hf.prodMap hg).aemeasurable ?_).mpr ?_⟩
  · exact b.mLeft.comp measurable_fst (measurableSet_singleton t)
  · exact ht.mono fun _ hx => hx.1

theorem tail_decomposition (p : Measure (X × Y)) [IsProbabilityMeasure p]
    (hp : p ≪ p.fst.prod p.snd)
    {C T : ℝ} (hC : C < 1 / 4) (hT : 0 < T)
    (ht : ∀ t > T, t ^ 2 * (p.fst.prod p.snd).real
      {x | t < (p.rnDeriv (p.fst.prod p.snd) x).toReal} ≤ C) :
    let a := greatest p
    let A := Joint.atoms p a.left
    A.Finite ∧ ((A.ncard : ℝ) * (1 + Real.sqrt (1 - 4 * C)) ≤ 2 * T) ∧
    (∀ᵐ x ∂p, a.left x.1 ∈ A) ∧
    (∀ U, CommonEvent p U ↔ ∃ D : Set ℕ, U =ᵐ[p] {x | a.left x.1 ∈ D}) ∧
    ∀ s ∈ A, let r := cond p (a.level s)
            IsProbabilityMeasure r ∧ r ≪ r.fst.prod r.snd ∧ Trivial r := by
  let a := greatest p
  obtain ⟨hf, hb⟩ := Joint.count_from_tail p a.mLeft a.mRight a.agree hp hC hT ht
  refine ⟨hf, hb, Joint.ae_atom p a.mLeft a.mRight a.agree hp, commonEvent_iff hp, ?_⟩
  intro s hs
  apply fixed_state hp
  intro hz
  have hh : 0 < p.real (a.level s) := hs
  exact hh.ne' ((measureReal_eq_zero_iff (measure_ne_top p _)).mpr hz)

end Readout

end CommonStates
