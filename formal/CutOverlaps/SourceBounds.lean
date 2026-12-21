import CutOverlaps.HistoryIdentity

/-! Ordinary spelling information for a stationary ergodic
finite source. The lower and upper comparisons use exactly the
same finite histories later used for coded observations. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {t : ℝ}

theorem past_readable (m : ℕ) (Z : ℕ → Cells (Path A)) :
    Readable p Z (Grid.past A m) := by
  intro ε he
  let G := fun (_ : ℕ) (i : ℕ) => setOf (fun _ : Path A => m ≤ i)
  refine ⟨univ,MeasurableSet.univ,by simpa using he.le,G,?_,?_⟩
  · intro n i _ x hx y hy
    have h : y ∈ (Grid.moved (Grid.past A i) i).atPoint x := by
      rw [Chunk.at_start]
      exact hy.2.2
    exact Grid.past_refines (show m ≤ i from hx) (shift i x) h
  exact ae_of_all _ fun _ => (eventually_ge_atTop m).mono fun _ hi _ _ _ => hi

theorem source_upper (gt : sourceRate p < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, information p n x ≤ n*t := by
  obtain ⟨m,small⟩ := exists_lt_of_ciInf_lt gt
  have h := (past_readable p m (fun _ => trivialCells A)).upper small
  simpa only [bill,word_score] using h

theorem source_lower (lt : t < sourceRate p) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, n*t ≤ information p n x := by
  have short : Short (fun _ => 0) := by
    intro ε he
    exact Eventually.of_forall fun n => by rw [Nat.cast_zero]; positivity
  have growth : ∀ i, (Grid.moved (Grid.past A (i+1)) (i+1)).refines
      ((Grid.moved (Grid.past A i) i).pair (nextLetter A i)) := by
    intro i
    rw [Chunk.at_start,Chunk.at_start,Chunk.join_words]
    exact fun _ => Subset.rfl
  have sees : ∀ᶠ n in atTop, ∀ i < n, (0:ℕ) ≤ i →
      (Grid.moved (Grid.past A i) i).refines (given (trivialCells A) i) := by
    refine Eventually.of_forall fun n i _ _ => ?_
    rw [Chunk.at_start,given,pair_trivial]
    exact fun _ => Subset.rfl
  have h := fine_history p (Z := fun _ => trivialCells A) (m := fun _ => 0)
    (fun _ _ le => Grid.past_refines le) growth sees short
    (fun i => ciInf_le (ordinary_below p) i) lt
  simpa only [bill,word_score] using h

end CutOverlaps.Information
