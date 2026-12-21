import CutOverlaps.ProposalTest
import CutOverlaps.GridWitness

/-! One split at a time. The geometric input consists of choosing
the proposed side and a test on the unrestricted experiment, for
each unresolved collection in one report and continuation. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Decision

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    {a : Selection e j b N β} {σ : Measure S} [IsProbabilityMeasure σ]
    {O : Cells (Path A × S)} {F V : Cells (Path A)}

def Offers (a : Selection e j b N β) (σ : Measure S) (F V : Cells (Path A))
    (O : Cells (Path A × S)) :=
  ∀ D, MeasurableSet D → Stable (a.WH.read measurable_fst) D →
    (∀ x ∈ D, D ⊆ Prod.fst ⁻¹' (F.pair a.H).atPoint x.1) →
    ¬ Solved (a.sample.prod σ) (V.read measurable_fst) D →
    ∃ L, ∃ mL : MeasurableSet L, (a.WH.read measurable_fst).refines (Cells.flag L mL) ∧
      Nonempty (Proposal a σ O D L)

theorem Offers.forest (offers : Offers a σ F V O) (wf : (words A b).refines F) :
    Forest (a.sample.prod σ)
      (((words A b).read measurable_fst).pair (a.H.read measurable_fst))
      (V.read measurable_fst) O ((F.read measurable_fst).pair (a.H.read measurable_fst))
      β (decisionFloor A N) := by
  let U : Cells (Path A × S) := a.WH.read measurable_fst
  let R : Cells (Path A × S) := (F.pair a.H).read measurable_fst
  have ur : U.refines R := fun x _ h => ⟨wf x.1 h.1,h.2⟩
  change Forest _ U _ O R _ _
  intro B hB
  have st : Stable U B := by
    intro x hx
    rw [←R.eq_of_mem hB hx]
    exact ur x
  refine Cuts.build ?_ (R.part_meas hB) st
  intro D sub mD sat unsolved
  have same : ∀ x ∈ D, D ⊆ R.atPoint x := by
    intro x hx
    rw [R.eq_of_mem hB (sub hx)]
    exact sub
  obtain ⟨L,mL,k,⟨t⟩⟩ := offers D mD sat same unsolved
  exact ⟨L,mL,k,⟨t.test mD mL k (fun x hx _ h => (same x hx h).2) sat unsolved⟩⟩

variable {Y B : Cells (Path A × S)}

theorem Offers.entropy (offers : Offers a σ F V (Y.pair B))
    (wf : (words A b).refines F)
    (read : Y.refines (a.H.read measurable_fst)) (flag : B.parts.card ≤ 2)
    (scale : 48 ≤ β * (1 + 2*(N:ℝ))) :
    Cells.entropy (a.sample.prod σ) univ (V.read measurable_fst)
      ((F.read measurable_fst).pair (a.H.read measurable_fst)) ≤
      24/β * (1 + Cells.cmi (a.sample.prod σ) ((words A b).read measurable_fst)
        Y (F.read measurable_fst)) := by
  have bound : 48 ≤ β * bits (decisionFloor A N) := scale.trans
    (mul_le_mul_of_nonneg_left (threshold Fintype.card_pos) a.pos.le)
  exact (offers.forest wf).common (decisionFloor_pos A N) a.pos bound read flag

end CutOverlaps.Grid
