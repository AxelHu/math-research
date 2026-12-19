import AnalyticSpectrum.FlagStep

/-! A flag is a finite sequence of surjective maps between possibly
different finite label types, with strictly increasing exponents ending
at one. The final map to a singleton is implicit. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

universe u

inductive LabelFlag : Type u → ℝ → Type (u + 1) where
  | last {I : Type u} {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) : LabelFlag I q
  | step {I J : Type u} [Fintype J] [DecidableEq J] {q r : ℝ}
      (hq : 0 ≤ q) (hqr : q < r) (g : I → J) (hg : Function.Surjective g)
      (tail : LabelFlag J r) : LabelFlag I q

namespace LabelFlag

/-- Sum of the increments in the exponents times the marginal entropies. -/
def weighted : {I : Type u} → {q : ℝ} → LabelFlag I q → [Fintype I] → (I → ℝ) → ℝ
  | _, q, .last _ _, _, a => (1 - q) * Shannon a
  | _, q, @LabelFlag.step _ _ _ _ _ r _ _ g _ tail, _, a =>
      (r - q) * Shannon a + weighted tail (cell g a)

/-- Weighted sum of conditional entropies. The coarsening is deterministic,
so each conditional entropy is a difference of Shannon entropies. -/
def conditional : {I : Type u} → {q : ℝ} → LabelFlag I q → [Fintype I] → (I → ℝ) → ℝ
  | _, _, .last _ _, _, a => Shannon a
  | _, _, @LabelFlag.step _ _ _ _ _ r _ _ g _ tail, _, a =>
      r * (Shannon a - Shannon (cell g a)) + conditional tail (cell g a)

/-- Iterate the power-sum map without normalizing the intermediate weights. -/
def partition : {I : Type u} → {q : ℝ} → LabelFlag I q → [Fintype I] → (I → ℝ) → ℝ
  | _, q, .last _ _, _, p => powerSum p q
  | _, q, @LabelFlag.step _ _ _ _ _ r _ _ g _ tail, _, p =>
      partition tail (cell g (powered p q r))

/-- Compute the maximizing law backwards from the top of the flag. -/
def optimizer : {I : Type u} → {q : ℝ} → LabelFlag I q → [Fintype I] → (I → ℝ) → (I → ℝ)
  | _, q, .last _ _, _, p => tilt p q
  | _, q, @LabelFlag.step _ _ _ _ _ r _ _ g _ tail, _, p =>
      liftCells g (powered p q r) (optimizer tail (cell g (powered p q r)))

variable {I : Type u} {q : ℝ} (f : LabelFlag I q)

theorem entropy_telescope : ∀ [Fintype I] (a : I → ℝ),
    f.weighted a + q * Shannon a = f.conditional a := by
  induction f with
  | last =>
    intro inst a
    simp only [weighted, conditional]
    ring
  | step _ _ g _ tail ih =>
    intro inst a
    simp only [weighted, conditional]
    linarith [ih (cell g a)]

theorem objective_eq [Fintype I] {p : I → ℝ} (hp : ∀ i, 0 < p i) (a : I → ℝ) :
    f.weighted a - q * KL a p = f.conditional a + q * ∑ i, a i * log (p i) := by
  rw [KL_expand a hp, ← f.entropy_telescope]
  ring

end LabelFlag

end AnalyticSpectrum
