import BarrierPhase.Recursion

/-!
# Iterating a strict upper comparison

At positions where the proposed bound is already at least one,
no contraction is required. Elsewhere the union bound suffices.
-/

namespace BarrierPhase.Family

open Real Filter Topology

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)

theorem offspring_le {g h : ℝ → ℝ} {a : ℝ}
    (le : ∀ t, g t ≤ a*h t) :
    F.P.avg (F.offspring g) ≤ a*F.P.avg (F.offspring h) := by
  rw [← F.P.mul]
  apply F.P.mono
  intro u
  unfold offspring
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (le _) (F.active_nonneg u i)

theorem contract {u : ℝ → ℝ} {δ r K : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hK : 0 ≤ K)
    (hu : ∀ y, 0 ≤ u y) (hl : ∀ y, y ≤ 0 → 1 ≤ K*u y)
    (hs : ∀ y, y ≤ 0 → u y < 1 →
      F.P.avg (F.offspring (fun t ↦ u (y+t-δ))) ≤ r*u y)
    (y : ℝ) : F.survival δ y ≤ u y := by
  have hi (n : ℕ) (z : ℝ) : F.val δ n z ≤ (1+K*r^n)*u z := by
    induction n generalizing z with
    | zero =>
      rw [val,pow_zero,mul_one,add_mul,one_mul]
      split
      · rename_i hz
        exact (hl z hz).trans (le_add_of_nonneg_left (hu z))
      · exact add_nonneg (hu z) (mul_nonneg hK (hu z))
    | succ n ih =>
      have hp : 0 ≤ 1+K*r^n := by positivity
      have hq : 1 ≤ 1+K*r^(n+1) := le_add_of_nonneg_right (by positivity)
      by_cases hz : z ≤ 0
      · rcases le_or_gt 1 (u z) with h|h
        · exact (F.val_bounds _ _ _).2.trans (h.trans (le_mul_of_one_le_left (hu z) hq))
        · rw [F.val_legal hz]
          apply le_trans (F.next_upper (fun _ ↦ F.val_bounds _ _ _))
          apply le_trans (F.offspring_le (h := fun t ↦ u (z+t-δ))
            (a := 1+K*r^n) (fun _ ↦ ih _))
          apply le_trans (mul_le_mul_of_nonneg_left (hs z hz h) hp)
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (hu z)
          rw [pow_succ]
          linarith
      · rw [F.val_illegal hz]
        exact mul_nonneg (by positivity) (hu z)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  have ht' : Tendsto (fun n : ℕ ↦ (1+K*r^n)*u y) atTop (𝓝 (u y)) := by
    simpa using ((ht.const_mul K).const_add 1).mul_const (u y)
  exact ge_of_tendsto ht' (Eventually.of_forall fun n ↦
    (F.survival_le _ _ n).trans (hi n y))

end

end BarrierPhase.Family
