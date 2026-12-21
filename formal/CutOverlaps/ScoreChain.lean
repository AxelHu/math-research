import CutOverlaps.MomentBound
import CutOverlaps.QuoteRecovery

/-! A pointwise chain rule before integration. The conditioning
partition is permitted to depend on the final horizon. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) (Z : Cells (Path A))

def nextLetter (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (i : ℕ) := Grid.moved (words A 1) i

def given (i : ℕ) := Z.pair (words A i)

def bill (n : ℕ) := score p.law univ (words A n) Z

theorem reveal (i : ℕ) :
    given Z (i+1) = (given Z i).pair (nextLetter A i) := by
  rw [given,given,Chunk.join_words,pair_assoc]
  rfl

theorem zero (x : Path A) : bill p Z 0 x = 0 := by
  have eq : words A 0 = trivialCells A := by
    apply Cells.ext
    intro y
    ext z
    change block 0 0 z = block 0 0 y ↔ True
    exact iff_true_intro (funext fun i => Fin.elim0 i)
  have ident : Z.pair (trivialCells A) = Z := by rw [Cells.pair_comm,pair_trivial]
  simp only [bill,score,eq,ident,sub_self]

theorem step (n : ℕ) (x : Path A) :
    bill p Z (n+1) x =
      bill p Z n x + score p.law univ (nextLetter A n) (given Z n) x := by
  change pointCost p.law univ (given Z (n+1)) x - pointCost p.law univ Z x =
    pointCost p.law univ (given Z n) x - pointCost p.law univ Z x + _
  rw [reveal,score]
  ring

theorem add (n : ℕ) (x : Path A) :
    (∑ i ∈ Finset.range n, score p.law univ (nextLetter A i) (given Z i) x) = bill p Z n x := by
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty,zero]
  | succ n ih => rw [Finset.sum_range_succ,ih,step]

theorem strong_history {R : ℕ → Cells (Path A)} {m n : ℕ}
    (h : ∀ i < n, (R (i+1)).refines ((R i).pair (nextLetter A i)))
    (sees : ∀ i < n, m ≤ i → (R i).refines (given Z i)) :
    Moment p.law (fun x =>
      (∑ i ∈ Finset.range n, if i < m then 0 else
        score p.law univ (nextLetter A i) (R i) x) - bill p Z n x) 1 := by
  let F := fun i => if i < m then score p.law univ (nextLetter A i) (R i) else
    score p.law univ (nextLetter A i) (given Z i)
  have quotes : ∀ i < n, Quote p.law (nextLetter A i) (R i) 1 (F i) := by
    intro i hi
    unfold F
    split
    · exact Quote.exact_row _ _ (fun _ => Subset.rfl)
    · exact Quote.exact_row _ _ (sees i hi (by omega))
  have mg := quote_moment zero_le_one quotes h
  rw [one_pow] at mg
  apply mg.mono
  filter_upwards [ae_all_iff.mpr (fun i => score_nonnegative p.law
    (nextLetter A i) (given Z i))] with x nn
  rw [←add,←Finset.sum_sub_distrib,profit]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i < m
  · simp only [F,if_pos hi,sub_self]
    exact sub_nonpos.mpr (nn i)
  simp [F,hi]

end CutOverlaps.Information
