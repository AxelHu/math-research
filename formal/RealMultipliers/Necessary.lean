import RealMultipliers.Forcing
import RealMultipliers.Swaps

/-! Lower bounds for changing a multiplier using adjacent transpositions.
No restrictions are placed on the intermediate words of the path. -/
noncomputable section
namespace RealMultipliers

namespace Blocks
variable {ι : Type*} [DecidableEq ι] {u v w : List ι} {s : ℕ}

theorem changes_triangle (he : u.length = v.length) (w : List ι) :
    changes u w ≤ changes u v + changes v w := by
  unfold changes
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp_all

theorem Swaps.hamming (h : Swaps s u v) : changes u v ≤ 2 * s := by
  induction h with
  | refl u => simp [changes]
  | step p a b q =>
    induction p with
    | nil =>
      rw [List.nil_append, List.nil_append, changes_cons, changes_cons]
      have hzero : changes q q = 0 := by simp [changes]
      split_ifs <;> omega
    | cons i p ih => simpa [changes_cons] using ih
  | trans h _ ih ih' =>
    rw [Nat.mul_add]
    exact (changes_triangle h.perm.length_eq _).trans (Nat.add_le_add ih ih')

end Blocks
open Blocks

/-- A fixed nonzero error forces exponentially many letters and at least
exponentially many transpositions divided by the window length. -/
theorem Family.necessary {ι : Type*} [Finite ι] [DecidableEq ι] {Ω : Set ℂ}
    {φ : ι → ℂ → ℂ} (F : Family Ω φ) {α δ : ℝ} (hα : Critical Ω φ α) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → ∀ s : ℕ, ∀ u v : List ι, u ≠ [] → v ≠ [] →
      Swaps s u v → (∀ b : List ι, (cyclic k u).count b = (cyclic k v).count b) →
      ∀ y ∈ Ω, ∀ z ∈ Ω, word φ u y = y → word φ v z = z →
        δ ≤ ‖deriv (word φ u) y / deriv (word φ v) z - 1‖ →
          c * Real.exp (α * k) ≤ u.length ∧ c * Real.exp (α * k) / k ≤ s := by
  obtain ⟨C, hC, hforce⟩ := F.forcing hα
  have hlog := Real.log_pos (show (1 : ℝ) < 1 + δ by linarith)
  refine ⟨Real.log (1+δ) / (2*C), by positivity, ?_⟩
  intro k hk s u v hu hv hsw hc y hy z hz fy fz hd
  have hf := hd.trans (hforce k hk u v hu hv hsw.perm.length_eq hc y hy z hz fy fz)
  let m := min u.length (k * changes u v)
  have he : Real.log (1+δ) ≤ C * m * Real.exp (-α * k) := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at he
  have hm : (m : ℝ) ≤ u.length := by exact_mod_cast min_le_left _ _
  have hs : (m : ℝ) ≤ k * (2 * (s : ℝ)) := by
    exact_mod_cast (min_le_right _ _).trans (Nat.mul_le_mul_left k hsw.hamming)
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hm hC.le]
  · rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs hC.le]

end RealMultipliers
