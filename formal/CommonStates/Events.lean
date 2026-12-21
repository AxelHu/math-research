import CommonStates.Greatest

/-!
# The intersection of past and future modulo null sets

A set need not itself be measurable. It suffices that it have measurable
versions on the two sides. This accounts for the completions.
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


def CommonEvent (p : Measure (X × Y)) (U : Set (X × Y)) : Prop :=
  ∃ (A : Set X) (B : Set Y), MeasurableSet A ∧ MeasurableSet B ∧
    U =ᵐ[p] (Prod.fst ⁻¹' A) ∧ U =ᵐ[p] (Prod.snd ⁻¹' B)

theorem event_of_readout (a : Readout p S) {D : Set S} (hD : MeasurableSet D)
    {U : Set (X × Y)} (hu : U =ᵐ[p] {x | a.left x.1 ∈ D}) : CommonEvent p U := by
  refine ⟨a.left ⁻¹' D, a.right ⁻¹' D, a.mLeft hD, a.mRight hD, hu, hu.trans ?_⟩
  filter_upwards [a.agree] with x hx
  change (a.left x.1 ∈ D) = (a.right x.2 ∈ D)
  rw [hx]

variable [IsProbabilityMeasure p]

theorem commonEvent_iff (hp : p ≪ p.fst.prod p.snd) (U : Set (X × Y)) :
    CommonEvent p U ↔ ∃ D : Set ℕ, U =ᵐ[p] {x | (greatest p).left x.1 ∈ D} := by
  classical
  constructor
  · rintro ⟨A, B, hA, hB, hu, hv⟩
    let L := fun x => if x ∈ A then (1 : ℕ) else 0
    let R := fun y => if y ∈ B then (1 : ℕ) else 0
    have he : ∀ᵐ x ∂p, L x.1 = R x.2 := by
      filter_upwards [hu.symm.trans hv] with x hx
      change (x.1 ∈ A) = (x.2 ∈ B) at hx
      simp only [L, R, hx]
    let b : Readout p ℕ :=
      ⟨L, R, Measurable.ite hA measurable_const measurable_const,
        Measurable.ite hB measurable_const measurable_const, he⟩
    obtain ⟨g, _, hg⟩ := greatest_factors hp b
    refine ⟨g ⁻¹' {1}, hu.trans ?_⟩
    filter_upwards [hg] with x hx
    change (x.1 ∈ A) = (g ((greatest p).left x.1) = 1)
    rw [← hx.1]
    change (x.1 ∈ A) = (L x.1 = 1)
    simp [L]
  · rintro ⟨D, hD⟩
    exact event_of_readout (greatest p) (Set.to_countable D).measurableSet hD

/-- Below one fifth, all common events are null or conull. -/
theorem trivial_below_fifth (hp : p ≪ p.fst.prod p.snd)
    {C : ℝ} (hC : C < 1 / 5)
    (ht : ∀ t > (0 : ℝ), t ^ 2 * (p.fst.prod p.snd).real
      {x | t < |(p.rnDeriv (p.fst.prod p.snd) x).toReal - 1|} ≤ C)
    {U : Set (X × Y)} (hu : CommonEvent p U) :
    U =ᵐ[p] (∅ : Set (X × Y)) ∨ U =ᵐ[p] Set.univ := by
  obtain ⟨D, hD⟩ := (commonEvent_iff hp U).mp hu
  let a := greatest p
  obtain ⟨s, hs⟩ := Joint.constant_below_fifth p a.mLeft a.mRight a.agree hp hC ht
  by_cases h : s ∈ D
  · right
    apply hD.trans
    filter_upwards [hs] with x hx
    exact propext (iff_of_true (show a.left x.1 ∈ D by rw [hx.1]; exact h) (Set.mem_univ x))
  · left
    apply hD.trans
    filter_upwards [hs] with x hx
    exact propext (iff_of_false (show a.left x.1 ∉ D by rw [hx.1]; exact h) (Set.notMem_empty x))

end Readout

end CommonStates
