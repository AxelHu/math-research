import CutOverlaps.GridLayout

/-! Constructing one split. The same chart supplies all choices
at all deeper nodes in that report and continuation. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components Decision

universe uX

variable {A ι S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace S]
    {p : Process A} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    {ε η β : ℝ} {b N : ℕ} {e : Ends p ν ε η} {j : ι}
    {a : Selection e j b N β} {σ : Measure S} [IsProbabilityMeasure σ]
    {O : Cells (Path A × S)} {U D : Set (Path A × S)} {F V : Cells (Path A)}

theorem Layout.cut (l : Layout a σ V O U) (mD : MeasurableSet D)
    (sub : D ∩ (Prod.fst ⁻¹' a.T) ⊆ U)
    (unsolved : ¬ Solved (a.sample.prod σ) (V.read measurable_fst) D) :
    ∃ L, ∃ mL : MeasurableSet L, (a.WH.read measurable_fst).refines (Cells.flag L mL) ∧
      Nonempty (Proposal a σ O D L) := by
  obtain ⟨k,lo,hi,cover,miss⟩ := l.band sub unsolved
  have index := spelling_known (S := S) a
  obtain ⟨B,low,⟨z,hz,mem⟩,far⟩ := orient (a.sample.prod σ) mD index miss
  have tests := (l.probes k lo hi).mono sub
  obtain ⟨E,mE,rd,good,bad⟩ := tests.combine (half_pos (decisionFloor_pos A N)).le cover far
  refine ⟨_,index.side B,index.read B,⟨⟨E,mE,rd,low,⟨z,⟨hz.1,mem⟩,hz.2⟩,?_,?_⟩⟩⟩
  · intro y hy live
    exact good y ⟨hy.1,live⟩ hy.2
  intro y hy live
  exact bad y ⟨hy.1,live⟩ hy.2

def Pieces (a : Selection e j b N β) (σ : Measure S) (F V : Cells (Path A))
    (O : Cells (Path A × S)) :=
  ∀ z : Path A × S, z.1 ∈ a.T → Nonempty (Layout.{uX,_,_,_} a σ V O
    ((Prod.fst ⁻¹' (F.pair a.H).atPoint z.1) ∩ (Prod.fst ⁻¹' a.T)))

theorem Pieces.offers (pieces : Pieces a σ F V O) : Offers a σ F V O := by
  intro D mD _ same unsolved
  have live : (D ∩ (Prod.fst ⁻¹' a.T)).Nonempty := by
    by_contra empty
    exact unsolved (solved_on (a.supported σ) (fun z hz => (empty ⟨z,hz⟩).elim))
  obtain ⟨z,hz⟩ := live
  obtain ⟨l⟩ := pieces z hz.2
  exact l.cut mD (inter_subset_inter (same z hz.1) Subset.rfl) unsolved

end CutOverlaps.Grid
