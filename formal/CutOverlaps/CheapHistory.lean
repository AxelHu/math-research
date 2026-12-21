import CutOverlaps.WeakHistory
import CutOverlaps.FailureFrequency

/-! A one-sided information bound in the other direction.
It is enough to recover one fixed near-optimal history at
a time, on a set of arbitrarily high empirical frequency. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    {p : Process A} {Z : ℕ → Cells (Path A)} {R : Cells (Path A)} {t : ℝ}

theorem Readable.upper (h : Readable p Z R) (above : entropy p.law univ (words A 1) R < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, bill p (Z n) n x ≤ n*t := by
  let H := entropy p.law univ (words A 1) R
  let b := (t-H)/3
  have hb : 0 < b := div_pos (sub_pos.mpr above) (by norm_num)
  obtain ⟨δ,hd,unit,price⟩ := choose_smoothing (Fintype.card A) hb
  have nn := bits_nonneg hd.le unit
  let ε := b / (3*(bits δ+1))
  have he : 0 < ε := by unfold ε; positivity
  have budget : bits δ*(3*ε) ≤ b := by
    have eq : (3*(bits δ+1))*ε = b := mul_div_cancel₀ _ (by positivity)
    linarith only [eq,he]
  obtain ⟨B,mB,small,G,recov,late⟩ := h ε he
  let loss := fun n (x : Path A) => bill p (Z n) n x -
    ∑ i ∈ Finset.range n, (score p.law univ (nextLetter A i) (Grid.moved R i) x +
      bits δ * bit (G n i)ᶜ x)
  have priced : ∀ᶠ n in atTop, Moment p.law (loss n) ((1+Fintype.card A*δ)^n) :=
    Eventually.of_forall fun n =>
      weak_history p (Z n) (R := fun i => Grid.moved R i) hd (recov n)
  have market := Moment.eventual (by positivity) price priced
  have limit := letter_upper p R (lt_add_of_pos_right H hb)
  filter_upwards [market,limit,failures p mB small he late] with x hx avg freq
  filter_upwards [hx,avg,freq] with n hn an fn'
  dsimp only [loss] at hn
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at hn
  have bound := mul_le_mul_of_nonneg_left fn' nn
  have slope : t = H+3*b := by unfold b; ring
  rw [slope]
  linarith only [hn,an,bound,mul_le_mul_of_nonneg_left budget (Nat.cast_nonneg n)]

end CutOverlaps.Information
