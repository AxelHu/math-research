import CutOverlaps.AnchorReading

/-! The output grid need not be sent. It is used only for the
entropy upper bound. The two anchor values are both charged
relative to this same grid and the exceptional report. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components Angles Phase Cells Decision

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {n : ℕ} {T : Set (Path A)}
    (d : Coding A K) (p : Process A)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem charge (F J U V Y : Cells (Path A)) :
    entropyOf p ((F.pair J).pair (U.pair V)) ≤
      entropyOf p Y + entropyOf p F + entropyOf p J +
      entropy p.law univ U (Y.pair F) + entropy p.law univ V (Y.pair F) := by
  have bound := swap_cost p ((F.pair J).pair (U.pair V)) Y
  rw [slice_chain p.law MeasurableSet.univ,slice_chain p.law MeasurableSet.univ,
    slice_chain p.law MeasurableSet.univ] at bound
  have ref : (Y.pair (F.pair J)).refines (Y.pair F) := under (F.fst J) _
  have one := entropy_mono p.law MeasurableSet.univ U ref
  have two := entropy_mono p.law MeasurableSet.univ V
    (((Y.pair (F.pair J)).fst U).trans ref)
  have nn := entropy_nonneg p.law MeasurableSet.univ Y ((F.pair J).pair (U.pair V))
  linarith only [bound,one,two,nn,conditional_le p F Y,conditional_le p J (Y.pair F)]

def report (h : Stable (words A n) T) (k m L : ℕ) (a b : Path A) :=
  ((emergency h).pair (Grid.moved (words A m) k)).pair
    ((reading d n L a).pair (reading d n L b))

theorem spelled (h : Stable (words A n) T) {k m : ℕ} (len : k+m=n)
    (L : ℕ) (a b : Path A) :
    (words A n).refines (report d h k m L a b) := by
  subst n
  exact ((Signal.records (indexed h)).pair ((Chunk.split k m).trans (snd _ _))).pair
    ((Signal.records (sample_index _ _ _ _)).pair (Signal.records (sample_index _ _ _ _)))

theorem bill (h : Stable (words A n) T) (k m L : ℕ) (a b : Path A)
    (Y : Cells (Path A)) {D : ℝ}
    (near : ∀ u : Path A, entropy p.law univ (reading d n L u) (Y.pair (emergency h)) ≤ D) :
    entropyOf p (report d h k m L a b) ≤
      entropyOf p Y + (1+p.law.real Tᶜ*(n*Grid.symbolBits (Fintype.card A))) +
      m*Grid.symbolBits (Fintype.card A) + D + D := by
  have cap := (First.spellings
    (show (words A m).refines (words A m) from fun _ => Subset.rfl) (trivialCells A)).price
    p.law Fintype.card_pos MeasurableSet.univ
  rw [probReal_univ,one_mul,First.bit_count] at cap
  have suffix : entropyOf p (Grid.moved (words A m) k) ≤
      m*Grid.symbolBits (Fintype.card A) :=
    (entropy_shift p (words A m) k).le.trans cap
  exact (charge p _ _ _ _ Y).trans (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl (emergency_cost p h)) suffix) (near a)) (near b))

end CutOverlaps.Anchor
