import SpreadProjections.Obstruction

/-! Combine all possible depths in expectation before comparing the two filtrations. -/

noncomputable section
open Finset
open scoped Classical

namespace SpreadProjections


namespace Law

variable {Ω : Type*} [Fintype Ω] (ν : Law Ω)

def tally (J : ℕ) (A : ℕ → Ω → Prop) := ∑ i ∈ range J, ν.mass (A i)

theorem tally_eq (J : ℕ) (A : ℕ → Ω → Prop) :
    ν.tally J A = ν.ev (fun x => count (range J) (fun i => A i x)) :=
  (ν.ev_count (range J) A).symm

theorem tally_nonneg (J : ℕ) (A : ℕ → Ω → Prop) : 0 ≤ ν.tally J A :=
  sum_nonneg (fun _ _ => ν.mass_nonneg _)

end Law

namespace ReverseTree

variable {Ω H K : Type*} {J b : ℕ} (R : ReverseTree Ω H K J b)
  [Fintype Ω] [Fintype H] [Fintype K] (ν μ : Law Ω)

theorem bill_sum (hac : ν.Dominated μ) (bad : ℕ → Ω → Prop) :
    (∑ i ∈ range J, ∑ d, ν.ev (R.bill ν μ bad i d)) ≤
      128 * ((b:ℝ)+1) * ν.kl μ + 16 * ((b:ℝ)+1) * ν.tally J bad := by
  have he (i d) : ν.ev (R.bill ν μ bad i d) =
      128 * ν.ev (R.readCost ν μ i d) +
        16 * ν.ev (ν.conditional (R.cut i d) (fun y => mark (bad i y))) := by
    unfold bill
    rw [Law.ev_add, Law.ev_scale, Law.ev_scale]
  simp only [he, sum_add_distrib, ← mul_sum]
  rw [R.probability_charge]
  unfold Law.tally
  linarith only [R.all_depths ν μ hac]

theorem accounting (hac : ν.Dominated μ) {useful marked bad : ℕ → Ω → Prop}
    (ho : R.Obstruction ν μ useful marked bad) :
    ν.tally J useful ≤ ν.tally J marked +
      (16 * ((b:ℝ)+1) + 1) * ν.tally J bad + 128 * ((b:ℝ)+1) * ν.kl μ := by
  have h (i) (hi : i ∈ range J) : ν.mass (useful i) ≤ ν.mass (marked i) +
      ν.mass (bad i) + ∑ d, ν.ev (R.bill ν μ bad i d) := by
    have hc := ν.ev_mono (fun _ hx => R.charge_path ν μ hac ho (mem_range.mp hi) hx)
    rw [Law.ev_add, Law.ev_add, Law.ev_indicator, Law.ev_indicator, Law.ev_indicator,
      ν.ev_sum _ (R.bill ν μ bad i)] at hc
    exact hc
  have ht := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib] at ht
  have hh := R.bill_sum ν μ hac bad
  unfold Law.tally at *
  linarith only [hh,ht]

end ReverseTree

end SpreadProjections
