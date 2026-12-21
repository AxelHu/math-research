import CutOverlaps.Proposal
import CutOverlaps.BuildTree

/-! Passing from an unrestricted proposal to the quantitative
binary test used in the entropy induction. The side probability
comes from the retained word floor. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Decision

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    {a : Selection e j b N β} {σ : Measure S} [IsProbabilityMeasure σ]
    {O V : Cells (Path A × S)} {D L : Set (Path A × S)}

theorem decisionFloor_pos (A : Type*) [Fintype A] (N : ℕ) :
    0 < decisionFloor A N := div_pos (Real.exp_pos _) (by norm_num)

theorem unresolved_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {V : Cells Ω} {D : Set Ω} (unresolved : ¬ Solved μ V D) : 0 < μ.real D := by
  by_contra! low
  have z := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm low measureReal_nonneg)
  have out : ∀ᵐ x ∂μ, x ∉ D := by simpa only [ae_iff,not_not,setOf_mem_eq] using z
  exact unresolved (out.mono fun _ hx hd => (hx hd).elim)

def Proposal.test (t : Proposal a σ O D L) (mD : MeasurableSet D)
    (mL : MeasurableSet L) (known : (a.WH.read measurable_fst).refines (Cells.flag L mL))
    (same : ∀ x ∈ D, D ⊆ Prod.fst ⁻¹' a.H.atPoint x.1)
    (stable : Stable (a.WH.read measurable_fst) D)
    (unresolved : ¬ Solved (a.sample.prod σ) V D) :
    Test (a.sample.prod σ) O β (decisionFloor A N) D L := by
  have low : decisionFloor A N * (a.sample.prod σ).real D ≤
      (a.sample.prod σ).real (D ∩ L) := by
    obtain ⟨x,hx,live⟩ := t.hit
    exact a.relative_floor σ live (stable.left known x hx) (same x hx.1)
  exact {
    E := t.E
    measurable := t.measurable
    read := t.read
    small := t.small
    pos := (mul_pos (decisionFloor_pos A N) (unresolved_mass unresolved)).trans_le low
    floor := low
    good := t.true_rate mD mL (stable.left known)
    bad := t.false_rate mD mL (stable.right known) }

end CutOverlaps.Grid
