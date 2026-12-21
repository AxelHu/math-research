import CutOverlaps.StationaryPrice
import CutOverlaps.TraceLift

/-! The finite trace at fixed phase, with actual words, past,
continuation and letter coordinates. The auxiliary probability
space is allowed but none of these readings use it. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components Cells

variable {A S : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [MeasurableSpace S] {b h j : ℕ}

def staticView (g : Scales A) (N m b : ℕ) (len : h ≤ j) (Y : Cells (Path A)) :
    Observations (Path A) where
  H := continuation A b h
  J := continuation A b j
  S := blank _
  Y := Y
  past := past A m
  coarse := g.atLevel (mid N)
  fine := g.atLevel (fine N)
  includes := continuation_refines b len
  nested := g.nested (mid_le_fine N)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem tail_fst {Y : Cells (Path A)} (after : ∀ x, later b (Y.atPoint x)) :
    onTail (S := S) b (Y.read measurable_fst) := by
  intro x y _ e
  exact (after x x y e).mp (Y.mem x)

def staticDirections (g : Scales A) (N m : ℕ) (len : h ≤ j) (Y : Cells (Path A))
    (hy : ∀ x, later b (Y.atPoint x)) :
    Directions b ((staticView g N m b len Y).lift (π := (Prod.fst : Path A × S → Path A))
      measurable_fst) where
  left := past A m
  past_eq := rfl
  negative := past_earlier _
  tail := by
    have seen : onTail (S := S) b ((continuation A b j).read measurable_fst) := by
      intro x y _ e
      change block b j y = block b j x
      funext i
      exact (e ((b:ℤ)+i.val) (by omega)).symm
    have unit : onTail (S := S) b ((blank (Path A)).read measurable_fst) := by
      intro x y _ _
      change y ∈ (blank (Path A)).atPoint x
      rw [blank_at]
      exact mem_univ _
    exact (seen.pair unit).pair (tail_fst hy)
  grid := tail_fst (g.future _)

theorem static_trace (g : Scales A) (p : Process A) (N : ℕ)
    (len : h ≤ j) (Y : Cells (Path A)) {K : ℝ} (hK : 0 ≤ K)
    (size : ((b+j:ℕ):ℝ) ≤ K*N)
    (loss : (∑ i ∈ Finset.range (b+j), g.loss p N i) ≤ K) :
    ∃ m, Nonempty (Trace p.law (words A b) (staticView g N m b len Y)
      K (drop (g.profile p K hK) N) N) := by
  obtain ⟨m,all⟩ := g.uniform p N K hK
  refine ⟨m,⟨{
    m := b+j
    history := history A m
    letter := moved (letter A)
    lo := moved (g.atLevel (low N))
    hi := moved (g.atLevel (highLevel N))
    start := ?_
    advance := fun i _ => history_next m i
    reads := history_reads m b j
    size := size
    profile := fun i _ => all i
    errors := ?_ }⟩⟩
  · change past A m = (past A m).pair (blank _)
    rw [Cells.pair_comm,pair_unit]
  exact le_trans (Finset.sum_le_sum (fun i _ => g.history_loss p m N i)) loss

end CutOverlaps.Grid
