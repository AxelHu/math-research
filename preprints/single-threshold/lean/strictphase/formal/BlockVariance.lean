import BarrierPotential
import CorrectedWalk

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Walk

variable {S I : Type*} [Fintype I] {P : Chain S I} {H M : S → ℝ} {D J : ℝ}
    (w : Walk P H M D J)

def price (b : ℕ) (J v : ℝ) := (4 * (1 + (b : ℝ) * J))⁻¹ * v

def margin (b : ℕ) (D J : ℝ) := D + ((b : ℝ) + 1) * J

def ceiling (b : ℕ) (D J θ : ℝ) := (b : ℝ) * Real.exp (θ * margin b D J)

def dec (M : S → ℝ) (θ : ℝ) (s : S) := Real.exp (-θ * M s)

theorem pot_nonneg (P : Chain S I) (M : S → ℝ) (θ : ℝ) (b : ℕ) (s : S) :
    0 ≤ P.pot (dec M θ) b s := by
  apply sum_nonneg
  intro n hn
  clear hn
  induction n generalizing s with
  | zero => exact (Real.exp_pos _).le
  | succ n ih =>
    exact sum_nonneg fun i _ => mul_nonneg (P.nonneg _ _) (ih _)

include w

theorem above (s : S) (hs : 0 < H s) : -D ≤ M s := by
  linarith [(abs_le.mp (w.correct s)).1]

theorem upper_potential {θ : ℝ} (hθ : 0 ≤ θ)
    (b : ℕ) (s : S) (hs : -(D+J) ≤ M s) :
    P.pot (dec M θ) b s ≤ ceiling b D J θ := by
  let L := margin b D J
  calc
    _ ≤ ∑ _k ∈ range b, Real.exp (θ * L) := by
      apply sum_le_sum
      intro k hk
      rw [← P.time_const (Real.exp (θ * L)) k s]
      refine w.time_band s k (fun t ht => Real.exp_le_exp.mpr ?_)
      have hk' : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast (mem_range.mp hk).le
      have hJ := w.J0
      have lower : -M t ≤ L := by
        unfold L margin
        linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_right hk' hJ]
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left lower hθ
    _ = ceiling b D J θ := by simp [ceiling, L]

theorem corrected_bound {b : ℕ} {v θ : ℝ}
    (var : ∀ s, v ≤ P.atTime (fun t => (M t - M s)^2) b s)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (n : ℕ) (s : S) (hs : 0 < H s) :
    price b J v * θ^2 * P.killed H (dec M θ) n s ≤
      ceiling b D J θ - P.pot (dec M θ) b s := by
  let V := P.pot (dec M θ) b
  let c := price b J v * θ^2
  have step_ok : ∀ t, 0 < H t → ∀ i, -(D+J) ≤ M (P.move t i) := by
    intro t ht i
    linarith [(abs_le.mp (w.jump t i)).1, w.above t ht]
  have gain : ∀ t, 0 < H t → c * dec M θ t ≤ P.step V t - V t := by
    intro t _
    unfold V
    rw [P.pot_diff]
    have hd := w.block_drift (var t) hθ hθ'
    unfold c price dec
    linarith
  have valid : -(D+J) ≤ M s := by linarith [w.above s hs, w.J0]
  have h := P.killed_bound H (fun t => c * dec M θ t) V (ceiling b D J θ)
    (fun t => -(D+J) ≤ M t) (w.upper_potential hθ b)
    step_ok gain n s valid
  rw [P.killed_smul] at h
  exact h

end Walk

end FlagRecovery.Barrier
