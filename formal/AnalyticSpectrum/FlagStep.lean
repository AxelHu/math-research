import AnalyticSpectrum.Cells
import AnalyticSpectrum.Tilt

/-! One exact step of the finite nested Gibbs recursion.
The power is taken before summing over the fibres. Intermediate reference
weights are positive but can have an arbitrary total mass. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I J : Type*}

def powered (p : I → ℝ) (q r : ℝ) (i : I) : ℝ := p i ^ (q / r)

theorem powered_pos {p : I → ℝ} (hp : ∀ i, 0 < p i) (q r : ℝ) (i : I) :
    0 < powered p q r i := rpow_pos_of_pos (hp i) (q / r)

theorem powered_zero (p : I → ℝ) (r : ℝ) (i : I) :
    powered p 0 r i = 1 := by
  rw [powered, zero_div, Real.rpow_zero]

variable [Fintype I] {p a : I → ℝ} {q r : ℝ}

/-- Absorb the first entropy coefficient by changing the reference weights. -/
theorem powered_KL (hp : ∀ i, 0 < p i) (a : I → ℝ) (q : ℝ) (hr : 0 < r) :
    (r - q) * Shannon a - q * KL a p = -(r * KL a (powered p q r)) := by
  have hsum : r * (∑ i, a i * log (powered p q r i)) = q * ∑ i, a i * log (p i) := by
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [powered, log_rpow (hp i)]
    calc
      _ = (r * (q / r)) * (a i * log (p i)) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hr.ne']
  rw [KL_expand a hp, KL_expand a (powered_pos hp q r)]
  linarith

variable [DecidableEq J] {g : I → J}

theorem powered_cell_pos (hg : Function.Surjective g) (hp : ∀ i, 0 < p i) (q r : ℝ)
    (j : J) : 0 < cell g (powered p q r) j := by
  obtain ⟨i, rfl⟩ := hg j
  exact (powered_pos hp q r i).trans_le
    (le_own_cell g (fun k => (powered_pos hp q r k).le) i)

theorem powered_cell_zero (g : I → J) (p : I → ℝ) (r : ℝ) (j : J) :
    cell g (powered p 0 r) j = ((univ.filter fun i => g i = j).card : ℝ) := by
  simp [cell, powered_zero]

variable [Fintype J]

/-- Equality of the one-step bound is exactly reconstruction from the
coarser law, even when the competitor assigns zero to an entire fibre. -/
theorem flag_step (hg : Function.Surjective g) (hp : ∀ i, 0 < p i)
    (ha : IsLaw a) (q : ℝ) (hr : 0 < r) :
    (r - q) * Shannon a - q * KL a p ≤
      -(r * KL (cell g a) (cell g (powered p q r))) ∧
    ((r - q) * Shannon a - q * KL a p =
      -(r * KL (cell g a) (cell g (powered p q r))) ↔
        a = liftCells g (powered p q r) (cell g a)) := by
  have hP := powered_pos hp q r
  have hH := powered_cell_pos hg hp q r
  rw [powered_KL hp a q hr, neg_le_neg_iff, neg_inj, mul_le_mul_iff_right₀ hr,
    mul_right_inj' hr.ne']
  exact ⟨KL_cells_le ha hP hH, KL_cells_eq_iff ha hP hH⟩

end AnalyticSpectrum
