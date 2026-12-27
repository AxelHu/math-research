import SparseMarkers.Digits
import Mathlib.NumberTheory.Real.Irrational

/-!
# Irrationality of the planar parameter

A common denominator at level zero propagates to every shifted tail.
The long unmarked stretches supply strictly positive tails tending to zero.
-/

noncomputable section

namespace IsolatedClusters.Plane

open SparseMarkers

private theorem denominators {b : ℕ} {a : ℤ} (he : (b : ℝ) * ξ 0 = a)
    (l : ℕ) : ∃ z : ℤ, (b : ℝ) * deficit l = z := by
  induction l with
  | zero =>
    refine ⟨(b : ℤ) - a, ?_⟩
    unfold ξ at he
    push_cast
    linarith
  | succ l ih =>
    obtain ⟨z, hz⟩ := ih
    have h := congrArg (fun x : ℝ => (b : ℝ) * x) (deficit_rec l)
    rcases binary l with h0 | h1
    · refine ⟨1024 * z, ?_⟩
      simp only [r, h0] at h
      push_cast
      linarith
    · refine ⟨1024 * z - 1023 * (b : ℤ), ?_⟩
      simp only [r, h1] at h
      push_cast
      linarith

theorem small_tail (j : ℕ) : 0 < deficit (h (j + 1) + 1) ∧
    deficit (h (j + 1) + 1) ≤ r ^ j := by
  let m := 4 * k (j + 1) + 6
  have hend : h (j + 1) + 1 + m = k (j + 1 + 1) := by
    rw [ks (j + 1)]
    have := kmin (j + 1)
    unfold m h
    omega
  have hgap : ∀ u, h (j + 1) + 1 ≤ u → u < h (j + 1) + 1 + m → ¬Mark u := by
    intro u h₁ h₂ hu
    rcases mark_zones hu (j + 1) with _ | _ <;> omega
  rw [gap_aux _ _ hgap, hend]
  constructor
  · apply mul_pos (pw m)
    rw [deficit_rec, bit_one (mk _), mul_one]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr rl)
      (mul_nonneg rp.le (deficit_bounds _).1)
  · apply (mul_le_of_le_one_right (pw _).le (deficit_bounds _).2).trans
    exact pm (by have := kmin (j + 1); unfold m; omega)

theorem irrational_parameter : Irrational (ξ 0) := by
  rintro ⟨q, hq⟩
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : (q.den : ℝ) * ξ 0 = q.num := by
    rw [← hq, Rat.cast_def, mul_comm, div_mul_cancel₀ _ hd.ne']
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1 / q.den by positivity) rl
  obtain ⟨z, hz⟩ := denominators he (h (j + 1) + 1)
  have ⟨h₁, h₂⟩ := small_tail j
  have hl : (0:ℝ) < z := hz ▸ mul_pos hd h₁
  have hu : (z:ℝ) < 1 := by
    rw [← hz, mul_comm]
    exact (lt_div_iff₀ hd).mp (h₂.trans_lt hj)
  have hl' : (0:ℤ) < z := by exact_mod_cast hl
  have hu' : z < (1:ℤ) := by exact_mod_cast hu
  omega

end IsolatedClusters.Plane
