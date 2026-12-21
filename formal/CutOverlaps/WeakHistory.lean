import CutOverlaps.ScoreChain

/-! Approximate history recovery gives the other direction of
the likelihood comparison. The process need only be stationary
for the subsequent estimates of the recovery failures. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Information
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) (Z : Cells (Path A))

theorem letter_card (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (i : ℕ) : (nextLetter A i).parts.card ≤ Fintype.card A := by
  let f := fun a : A => {x : Path A | x i = a}
  suffices (nextLetter A i).parts ⊆ Finset.univ.image f from
    (Finset.card_le_card this).trans (Finset.card_image_le.trans_eq (Finset.card_univ))
  intro U hu
  obtain ⟨x,rfl⟩ := (nextLetter A i).represented hu
  refine Finset.mem_image.mpr ⟨x i,Finset.mem_univ _,?_⟩
  ext y
  change y i = x i ↔ block 0 1 (shift i y) = block 0 1 (shift i x)
  constructor
  · intro h
    funext j
    fin_cases j
    simpa [block,shift] using h
  intro h
  simpa [block,shift] using congrFun h 0

theorem weak_history {R : ℕ → Cells (Path A)} {B : ℕ → Set (Path A)} {n : ℕ}
    {δ : ℝ} (hd : 0 < δ)
    (recover : ∀ i < n, ∀ x ∈ B i, B i ∩ (given Z i).atPoint x ⊆ (R i).atPoint x) :
    Moment p.law (fun x => bill p Z n x -
      ∑ i ∈ Finset.range n, (score p.law univ (nextLetter A i) (R i) x + bits δ * bit (B i)ᶜ x))
      ((1+Fintype.card A*δ)^n) := by
  let F := fun i => ask p.law (nextLetter A i) (given Z i) (R i) (B i) δ
  have quotes (i : ℕ) (_ : i < n) :
      Quote p.law (nextLetter A i) (given Z i) (1+Fintype.card A*δ) (F i) := by
    have q := Quote.guess (μ := p.law) (nextLetter A i) (given Z i) (R i) (B i) hd
    refine ⟨q.seen,?_⟩
    intro x
    obtain ⟨u,nn,le,valid⟩ := q.priced x
    exact ⟨u,nn,le.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (letter_card A i)) hd.le)),valid⟩
  have next : ∀ i < n, (given Z (i+1)).refines ((given Z i).pair (nextLetter A i)) := by
    intro i _
    rw [reveal]
    exact fun _ => Subset.rfl
  apply (quote_moment (by positivity) quotes next).mono
  have price (i : ℕ) : ∀ᵐ x ∂p.law, i < n →
      F i x ≤ score p.law univ (nextLetter A i) (R i) x + bits δ * bit (B i)ᶜ x := by
    by_cases hi : i < n
    · filter_upwards [ask_error (μ := p.law) (X := nextLetter A i) hd (recover i hi)]
        with x le
      exact fun _ => le
    exact ae_of_all _ fun _ h => (hi h).elim
  filter_upwards [ae_all_iff.mpr price] with x le
  rw [profit,Finset.sum_sub_distrib,add]
  exact sub_le_sub_left (Finset.sum_le_sum fun i hi => le i (Finset.mem_range.mp hi)) _

end CutOverlaps.Information
