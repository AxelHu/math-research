import CutOverlaps.AnchorPair

/-! Reveal the entire spelling on a rejected row and use a
single common symbol elsewhere. Its entropy charge is at most
one bit plus the rejected mass times the spelling length in bits. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Anchor
open Cells Decision

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {n : ℕ} {T : Set (Path A)}

def reject (n : ℕ) (T : Set (Path A)) (x : Path A) : Option (Word A n) :=
  if x ∈ T then none else some (block 0 n x)

theorem indexed (h : Stable (words A n) T) : Indexing (words A n) (reject n T) := by
  intro x y hit
  have same : y ∈ T ↔ x ∈ T := by
    refine ⟨fun hy => h y hy ?_,fun hx => h x hx hit⟩
    rw [(words A n).stable hit]
    exact (words A n).mem x
  unfold reject
  rw [same,show block 0 n y = block 0 n x from hit]

def emergency (h : Stable (words A n) T) := Signal.recording (indexed h)

theorem emergency_good (h : Stable (words A n) T) {x y : Path A}
    (hx : x ∈ T) : y ∈ (emergency h).atPoint x ↔ y ∈ T := by
  change reject n T y = reject n T x ↔ _
  simp [reject,hx]

theorem emergency_bad (h : Stable (words A n) T) {x y : Path A}
    (hx : x ∉ T) (hit : y ∈ (emergency h).atPoint x) : block 0 n y = block 0 n x := by
  change reject n T y = reject n T x at hit
  by_cases hy : y ∈ T
  · simp [reject,hx,hy] at hit
  simpa [reject,hx,hy] using hit

theorem emergency_cost [Nonempty A] (p : Process A) (h : Stable (words A n) T) :
    entropyOf p (emergency h) ≤ 1+p.law.real Tᶜ*(n*Grid.symbolBits (Fintype.card A)) := by
  let F := flag T h.measurable
  have one : entropyOf p F ≤ 1 := by
    simpa only [probReal_univ] using binary_bound p.law F (trivialCells A) (flag_size h.measurable)
  have rare := First.spellings (Signal.records (indexed h)) F
  have away : ∀ x ∉ Tᶜ, F.atPoint x ⊆ (emergency h).atPoint x := by
    intro x hx y hit
    have live := notMem_compl_iff.mp hx
    apply (emergency_good h live).mpr
    simpa [F,flag,live] using hit
  have price := rare.rare p.law Fintype.card_pos away
  rw [First.bit_count] at price
  change entropy p.law univ (emergency h) F ≤ _ at price
  linarith only [one,price,swap_cost p (emergency h) F,
    entropy_nonneg p.law MeasurableSet.univ F (emergency h)]

end CutOverlaps.Anchor
