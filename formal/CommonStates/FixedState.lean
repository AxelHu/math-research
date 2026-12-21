import CommonStates.Events
import CommonStates.Domination

/-!
# Conditioning at one common state

A reading on a single state can be extended by a shared constant outside
the state. Maximality then makes it constant on the state.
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


def level (a : Readout p ℕ) (s : ℕ) : Set (X × Y) := {x | a.left x.1 = s}

theorem measurable_level (a : Readout p ℕ) (s : ℕ) : MeasurableSet (a.level s) :=
  a.mLeft.comp measurable_fst (measurableSet_singleton s)

theorem ae_level_iff [IsFiniteMeasure p] (a : Readout p ℕ) (s : ℕ)
    {P : X × Y → Prop} :
    (∀ᵐ x ∂cond p (a.level s), P x) ↔ ∀ᵐ x ∂p, a.left x.1 = s → P x := by
  unfold ProbabilityTheory.cond
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (measure_ne_top p _)),
    ae_restrict_iff' (a.measurable_level s)]
  rfl

variable [IsProbabilityMeasure p]

theorem constant_on_state (hp : p ≪ p.fst.prod p.snd) (s : ℕ) [MeasurableEq S]
    (b : Readout (cond p ((greatest p).level s)) S) :
    ∃ t, ∀ᵐ x ∂cond p ((greatest p).level s), b.left x.1 = t ∧ b.right x.2 = t := by
  classical
  let a := greatest p
  have he := (ae_level_iff a s).mp b.agree
  obtain ⟨z, _⟩ := he.exists
  let c := b.left z.1
  let l (x : X) := if a.left x = s then b.left x else c
  let r (y : Y) := if a.right y = s then b.right y else c
  have hag : ∀ᵐ x ∂p, l x.1 = r x.2 := by
    filter_upwards [a.agree, he] with x hx hx'
    dsimp only [l, r]
    rw [← hx]
    split_ifs with h
    · exact hx' h
    · rfl
  let e : Readout p S :=
    ⟨l, r, Measurable.ite (a.mLeft (measurableSet_singleton s)) b.mLeft measurable_const,
      Measurable.ite (a.mRight (measurableSet_singleton s)) b.mRight measurable_const, hag⟩
  obtain ⟨g, _, hg⟩ := greatest_factors hp e
  refine ⟨g s, (ae_level_iff a s).mpr ?_⟩
  filter_upwards [he, hg] with x hx hx'
  intro hs
  have ht : l x.1 = g (a.left x.1) := hx'.1
  have h : b.left x.1 = g s := by simpa [l, hs] using ht
  exact ⟨h, (hx hs).symm.trans h⟩

def Trivial (p : Measure (X × Y)) : Prop :=
  ∀ U, CommonEvent p U → U =ᵐ[p] (∅ : Set (X × Y)) ∨ U =ᵐ[p] Set.univ

theorem trivial_of_constant {r : Measure (X × Y)} [IsProbabilityMeasure r]
    (hr : r ≪ r.fst.prod r.snd)
    (h : ∃ s, ∀ᵐ x ∂r, (greatest r).left x.1 = s) : Trivial r := by
  obtain ⟨s, hs⟩ := h
  intro U hU
  obtain ⟨D, hD⟩ := (commonEvent_iff hr U).mp hU
  by_cases hd : s ∈ D
  · right
    apply hD.trans
    filter_upwards [hs] with x hx
    exact propext (iff_of_true (show (greatest r).left x.1 ∈ D by rw [hx]; exact hd)
      (Set.mem_univ x))
  · left
    apply hD.trans
    filter_upwards [hs] with x hx
    exact propext (iff_of_false (show (greatest r).left x.1 ∉ D by rw [hx]; exact hd)
      (Set.notMem_empty x))

theorem fixed_state (hp : p ≪ p.fst.prod p.snd) (s : ℕ)
    (hs : p ((greatest p).level s) ≠ 0) :
    let r := cond p ((greatest p).level s)
    IsProbabilityMeasure r ∧ r ≪ r.fst.prod r.snd ∧ Trivial r := by
  let r := cond p ((greatest p).level s)
  letI : IsProbabilityMeasure r := cond_isProbabilityMeasure hs
  have hr : r ≪ r.fst.prod r.snd := Joint.after_conditioning hp _
  refine ⟨inferInstance, hr, trivial_of_constant hr ?_⟩
  obtain ⟨t, ht⟩ := constant_on_state hp s (greatest r)
  exact ⟨t, ht.mono fun _ hx => hx.1⟩

end Readout

end CommonStates
