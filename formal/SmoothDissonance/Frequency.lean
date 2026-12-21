import SmoothDissonance.Renewal
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Frequency cubes at first passage. A zero weight records a discarded word.
The profile may be centred differently on every frequency cube, but a
centre does not depend on the length of the middle word. -/

open Finset
namespace SmoothDissonance.Frequency

variable {B I A C : Type*} [Fintype B] [Fintype I] [Fintype A] [Fintype C]

noncomputable def fibreMass [DecidableEq I] (w : B → ℝ) (cell : B → I) (i : I) :=
  ∑ b ∈ univ.filter (fun b => cell b = i), w b

/-- The weights are the original probabilities restricted to the event.
There is no division by the probability of stopping at a given length. -/
theorem cube_majorant [DecidableEq I] (w : B → ℝ) (cell : B → I)
    (energy : B → ℝ) (peak : I → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hpeak : ∀ b, 0 < w b → energy b ≤ peak (cell b)) :
    ∑ b, w b * energy b ≤ ∑ i, fibreMass w cell i * peak i := by
  rw [← sum_fiberwise univ cell]
  apply sum_le_sum
  intro i _
  unfold fibreMass
  rw [sum_mul]
  apply sum_le_sum
  intro b hb
  rcases (hw b).eq_or_lt with h | h
  · simp [← h]
  rw [← (mem_filter.mp hb).2]
  exact mul_le_mul_of_nonneg_left (hpeak b h) h.le

/-- Integrate the squared Fourier majorant against all middle lengths at once. -/
theorem stopped_energy [DecidableEq I] (M : ℕ)
    (w : ℕ → B → ℝ) (cell : ℕ → B → I)
    (energy : ℕ → B → ℝ) (peak centre : I → ℝ)
    {d e L H : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (he : 0 ≤ e) (hL : 0 ≤ L)
    (hw : ∀ m < M, ∀ b, 0 ≤ w m b)
    (hpeak : ∀ m < M, ∀ b, 0 < w m b → energy m b ≤ peak (cell m b))
    (h0 : ∀ i, 0 ≤ peak i) (hgrid : ∑ i, peak i ≤ H)
    (hlocal : ∀ i m, m < M → fibreMass (w m) (cell m) i ≤
      L * (d * Real.exp (-((centre i + m*d)^2)) + e)) :
    ∑ m ∈ range M, ∑ b, w m b * energy m b ≤ L * (8 + M*e) * H := by
  calc
    _ ≤ ∑ m ∈ range M, ∑ i, fibreMass (w m) (cell m) i * peak i :=
      sum_le_sum fun m hm => cube_majorant _ _ _ _ (hw m (mem_range.mp hm))
        (hpeak m (mem_range.mp hm))
    _ ≤ ∑ i, (L * (8 + M*e)) * peak i := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Renewal.stopped_bound _ (centre i) d e L M hd hd' hL (hlocal i)) (h0 i)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hgrid (by positivity)

/-- Sum the first and last pieces with an upper estimate depending only
on the first piece. The last length must be the same throughout. -/
theorem both_ends (pa : A → ℝ) (pc : C → ℝ)
    (middle : A → C → ℝ) (cap : A → ℝ)
    (ha : ∀ a, 0 ≤ pa a) (hc : ∀ c, 0 ≤ pc c) (hone : ∑ c, pc c = 1)
    (h : ∀ a c, middle a c ≤ cap a) :
    ∑ a, ∑ c, pa a * pc c * middle a c ≤ ∑ a, pa a * cap a := by
  apply sum_le_sum
  intro a _
  calc
    _ ≤ ∑ c, pa a * pc c * cap a :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h a c) (mul_nonneg (ha a) (hc c))
    _ = _ := by rw [← sum_mul, ← mul_sum, hone, mul_one]

/-- Annulus costs with reciprocal radial profiles cancel one shell at
a time. The factor is the number of shells, independent of the length
range used to reach the stopping line. -/
theorem shell_bound [DecidableEq I] (pa : A → ℝ) (shell : A → I)
    (energy : A → ℝ) (t : I → ℝ) {L U : ℝ}
    (ha : ∀ a, 0 ≤ pa a) (ht : ∀ i, 0 < t i) (hU : 0 ≤ U)
    (houter : ∀ i, fibreMass pa shell i ≤ L * t i)
    (hinner : ∀ a, 0 < pa a → energy a ≤ U / t (shell a)) :
    ∑ a, pa a * energy a ≤ Fintype.card I * (L * U) := by
  calc
    _ ≤ ∑ i, fibreMass pa shell i * (U / t i) :=
      cube_majorant pa shell energy (fun i => U / t i) ha hinner
    _ ≤ ∑ _ : I, L * U := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ L * t i * (U / t i) :=
          mul_le_mul_of_nonneg_right (houter i) (div_nonneg hU (ht i).le)
        _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ (ht i).ne']
    _ = _ := by simp

end SmoothDissonance.Frequency
