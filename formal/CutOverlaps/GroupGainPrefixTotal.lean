import CutOverlaps.GroupGainPrefixRows
import CutOverlaps.TerminalDepth

/-! Total information paid by overlapping windows of length l.
Both the start index and the weight can depend on the sampled
prefix, while the entropy budget is deterministic. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
namespace CutOverlaps.GroupGain.Prefix
open Dictionary Cells Angles

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y] {b : ℕ}
    (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ]
    (x : Y → ℤ) (s : Word A b → ℤ)

theorem windows {H : ℕ → ℝ} (mono : Antitone H) {m l b : ℕ} (hb : m + l ≤ b) :
    (∑ j ∈ Finset.range m, (H (j+1) - H (j+1+l))) ≤ l * (H 0 - H b) := by
  have slide := Dictionary.Ledger.slide (fun i => -H (i+1)) l m
  simp only [neg_sub_neg, add_right_comm _ l 1] at slide
  rw [slide]
  have bound (i : ℕ) (hi : i ∈ Finset.range l) :
      H (i+1) - H (m+i+1) ≤ H 0 - H b := by
    have := Finset.mem_range.mp hi
    exact sub_le_sub (mono (Nat.zero_le _)) (mono (by omega))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_sum bound

theorem total {m l D : ℕ} {weight : ℕ → Path A → ℝ} {reward : ℝ}
    (hb : m + l ≤ b)
    (seen : ∀ j < m, Depends (j+1) (weight j))
    (bounds : ∀ j < m, ∀ w, 0 ≤ weight j w ∧ weight j w ≤ D)
    (paid : ∀ j < m, ∀ w, 0 < weight j w →
      reward * p.law.real (cylinder 0 (block 0 (j+1) w)) ≤
      Step.profit (μ.prod p.law) (O x s) (R A Y (j+1+l))
        (univ ×ˢ cylinder 0 (block 0 (j+1) w))) :
    reward * (∫ w, ∑ j ∈ Finset.range m, weight j w ∂p.law) ≤
      D * (l : ℝ) * (Dictionary.price (μ.prod (marginal p b))
        (fun t => x t.1 + s t.2) - Dictionary.price μ x) := by
  have it (j : ℕ) (hj : j ∈ Finset.range m) :=
    (seen j (Finset.mem_range.mp hj)).integrable p.law
  have rows (j : ℕ) (hj : j ∈ Finset.range m) := by
    have h := Finset.mem_range.mp hj
    exact paid_row p μ x s (seen j h) (bounds j h) (paid j h)
  rw [integral_finset_sum _ it, Finset.mul_sum]
  refine (Finset.sum_le_sum rows).trans ?_
  rw [← Finset.mul_sum, mul_assoc, ← profile_zero p μ x s, ← profile_end p μ x s]
  exact mul_le_mul_of_nonneg_left (windows (decreasing p μ x s) hb) (Nat.cast_nonneg _)

end CutOverlaps.GroupGain.Prefix
