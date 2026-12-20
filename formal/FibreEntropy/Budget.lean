import FibreEntropy.Selection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Exact summation of the varying strip costs
-/

open Real

namespace FibreEntropy
noncomputable section
open Stage

variable {ι : Type*} [DecidableEq ι] {v : ι → ℕ} {w : ι → ℝ}
  {s : Finset ι} {d : ℕ} {base A : ℝ} {l : List (Stage ι)} {x : ι}

theorem log_step (v : ι → ℕ) (hd : 0 < d) (hw : 0 < w x) :
    w x * ratio v w ⟨s, d, x⟩ + log (nextDen v ⟨s, d, x⟩) = log d := by
  have hD : 0 < lost v ⟨s, d, x⟩ := residual_pos hd _
  have hg : 0 < nextDen v ⟨s, d, x⟩ := Nat.gcd_pos_of_pos_left _ hd
  have hprod : lost v ⟨s, d, x⟩ * nextDen v ⟨s, d, x⟩ = d := recombine _ _
  change w x * (log (lost v ⟨s, d, x⟩) / w x) + _ = _
  rw [mul_div_cancel₀ _ hw.ne', ← Real.log_mul
    (Nat.cast_pos.mpr hD).ne' (Nat.cast_pos.mpr hg).ne', ← Nat.cast_mul, hprod]

/-- The exact sum of total remaining costs times increases of the ratio. -/
def increments (v : ι → ℕ) (w : ι → ℝ) : ℝ → List (Stage ι) → ℝ
  | _, [] => 0
  | r, a :: t =>
    a.total w * (a.ratio v w - r) + increments v w (a.ratio v w) t

theorem Plan.budget (plan : Plan v w s d base l) (hw : ∀ i, 0 < w i) :
    increments v w base l + base * (∑ i ∈ s, w i) = log d := by
  induction plan with
  | nil => simp [increments]
  | @cons s d base x tail hd hx _ _ _ ih =>
    have hlog := log_step (s := s) v hd (hw x)
    rw [increments]
    change (∑ i ∈ s, w i) * _ + _ + _ = _
    rw [← s.add_sum_erase w hx]
    linear_combination ih + hlog

/-- Each stage can be capped independently of the number of tiny factors.
The second alternative in `hc` is for constant prime factors. -/
theorem ratio_le_cap (hd : 0 < d) (hx : x ∈ s) (hv : d ∣ ∏ i ∈ s, v i)
    (hA : 0 < A) (hw : 0 < w x)
    (hc : A ≤ w x ∨ 0 < v x ∧ log (v x) ≤ w x) :
    ratio v w ⟨s, d, x⟩ ≤ 1 + log d / A := by
  have hD : 0 < lost v ⟨s, d, x⟩ := residual_pos hd _
  have hlog : 0 ≤ log d := Real.log_nonneg (by exact_mod_cast hd)
  change log (lost v ⟨s, d, x⟩) / w x ≤ _
  rcases hc with h|⟨hval, hconst⟩
  · have hle : lost v ⟨s, d, x⟩ ≤ d := Nat.le_of_dvd hd
      (by exact ⟨_, (recombine d (remainder v ⟨s, d, x⟩)).symm⟩)
    have h₁ := Real.log_le_log (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr hle)
    have h₂ := (div_le_div_of_nonneg_right h₁ hw.le).trans (div_le_div_of_nonneg_left hlog hA h)
    linarith
  · have hle := Nat.le_of_dvd hval (lost_dvd hd hx hv)
    have h₁ := Real.log_le_log (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr hle)
    have h₂ := (div_le_one hw).mpr (h₁.trans hconst)
    exact h₂.trans (le_add_of_nonneg_right (div_nonneg hlog hA.le))

theorem Plan.ratio_bounds (plan : Plan v w s d base l)
    (hA : 0 < A) (hw : ∀ i, 0 < w i)
    (hc : ∀ i, A ≤ w i ∨ 0 < v i ∧ log (v i) ≤ w i) :
    ∀ u ∈ l, u.ratio v w ≤ 1 + log d / A := by
  induction plan with
  | nil => simp
  | @cons s d base x tail hd hx hv _ _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ratio_le_cap hd hx hv hA (hw x) (hc x)
    · have hg : 0 < nextDen v ⟨s, d, x⟩ := Nat.gcd_pos_of_pos_left _ hd
      have hle : nextDen v ⟨s, d, x⟩ ≤ d := Nat.gcd_le_left _ hd
      exact (ih u hu).trans (add_le_add_right
        (div_le_div_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr hg) (Nat.cast_le.mpr hle)) hA.le) _)

end
end FibreEntropy
