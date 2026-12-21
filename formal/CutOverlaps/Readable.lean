import CutOverlaps.InitialCost

/-! Recoverability of one fixed finite history from one row
of the final problem. Recovery can fail on the translates of
a small set and on an almost surely finite initial segment. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) (Z : ℕ → Cells (Path A)) (R : Cells (Path A))

def Readable : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : Set (Path A), MeasurableSet B ∧ p.law.real Bᶜ ≤ ε ∧
    ∃ G : ℕ → ℕ → Set (Path A),
    (∀ n i, i < n → ∀ x ∈ G n i, G n i ∩ (given (Z n) i).atPoint x ⊆
      (Grid.moved R i).atPoint x) ∧
    ∀ᵐ x ∂p.law, ∀ᶠ i in atTop, ∀ n : ℕ, i < n → shift i x ∈ B → x ∈ G n i

theorem choose_smoothing (N : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1+N*δ < Real.exp (b*Real.log 2) := by
  have high := Real.one_lt_exp_iff.mpr (mul_pos hb log_two_pos)
  let r := (Real.exp (b*Real.log 2)-1)/((N:ℝ)+1)
  have h : 0 < r := div_pos (sub_pos.mpr high) (by positivity)
  have p := lt_min zero_lt_one h
  refine ⟨_,p,min_le_left _ _,?_⟩
  have le := (le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp (show min 1 r ≤ r from min_le_right _ _)
  linarith only [le,p]

theorem mean_clip :
    (∫ x, max 0 (score p.law univ (words A 1) R x) ∂p.law) =
      entropy p.law univ (words A 1) R := by
  rw [entropy,setIntegral_univ]
  exact integral_congr_ae ((score_nonnegative _ _ _).mono fun _ h => max_eq_right h)

theorem letter_upper {t : ℝ} (above : entropy p.law univ (words A 1) R < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range n, score p.law univ (nextLetter A i) (Grid.moved R i) x) ≤ n*t := by
  let f := fun x => max 0 (score p.law univ (words A 1) R x)
  have known : (R.pair (words A 1)).Known f := (Known.score p.law _ _).comp (max 0)
  have a := Drift.point_upper (p.ergodic (b := 1) one_ne_zero)
    known.measurable (known.integrable p.law) (fun _ => le_max_left _ _)
    ((mean_clip p R).trans_lt above)
  filter_upwards [a] with x hx
  filter_upwards [hx] with n hn
  rw [Drift.path_total] at hn
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hn
  rw [at_time]
  exact le_max_right _ _

end CutOverlaps.Information
