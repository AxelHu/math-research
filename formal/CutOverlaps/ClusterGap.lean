import CutOverlaps.ProductClusters
import CutOverlaps.ClusterScale

/-! Absorbing the size of the alphabet in the separation bounds.
The sufficient length threshold is independent of the refinement
level. No pair of distinct products needs to exist. -/

noncomputable section
namespace CutOverlaps.Components

theorem power_gap {t : ℝ} (ht : 4 ≤ t) :
    t ^ (7/2:ℝ) + t^2 ≤ t^4 := by
  have pos : 0 < t := by linarith
  have s : 2 ≤ t ^ (1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) pos.le).mpr (by linarith)
  have a : t ^ (7/2:ℝ) * 2 ≤ t ^ 4 := by
    calc
      _ ≤ t ^ (7/2:ℝ) * t ^ (1/2:ℝ) := mul_le_mul_of_nonneg_left s (by positivity)
      _ = t ^ 4 := by
        rw [←Real.rpow_add pos,show (7/2:ℝ)+1/2 = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have b : t^2 * 2 ≤ t^4 := by
    calc
      _ ≤ t^2 * t^2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      _ = t^4 := by ring
  linarith

theorem count_cost {m b N : ℕ} (hm : m ≤ N) (hb : b ≤ N) :
    ((m*b:ℕ):ℝ) ≤ magnitude N ^ 2 := by
  have t : (N:ℝ) ≤ magnitude N :=
    by linarith only [twice N,Nat.cast_nonneg (α := ℝ) N]
  rw [Nat.cast_mul,sq]
  exact mul_le_mul ((Nat.cast_le.mpr hm).trans t) ((Nat.cast_le.mpr hb).trans t)
    (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans t)

variable {A : Type*} [Fintype A] [Nonempty A] {b N : ℕ}

theorem gap (hm : Fintype.card A ≤ N) (hb : b ≤ N)
    {u v : ℝ} (extra : u + magnitude N ^ 2 ≤ v) :
    tolerance v ≤ cutoff A b (tolerance u) := by
  let m := Fintype.card A
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [cutoff_eq,le_div_iff₀ (pow_pos pos _),mul_comm]
  have rise : (m:ℝ) ≤ 2^m := by exact_mod_cast m.lt_two_pow_self.le
  calc
    _ ≤ ((2:ℝ)^m)^b * tolerance v :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le rise _) (tolerance_pos _).le
    _ = tolerance (v - (m*b:ℕ)) := by rw [←pow_mul,tolerance_cost]
    _ ≤ tolerance u := by
      apply tolerance_anti
      have z := count_cost (m := m) hm hb
      linarith only [z,extra]

theorem refined_gap (hm : Fintype.card A ≤ N) (hb : b ≤ N) :
    tolerance (2 * magnitude N ^ 2) ≤ cutoff A b (tolerance (magnitude N ^ 2)) :=
  gap hm hb (by linarith)

theorem tree_gap (hm : Fintype.card A ≤ N) (hb : b ≤ N) (big : 2 ≤ N) :
    tolerance (magnitude N ^ 4) ≤ cutoff A b (tolerance (magnitude N ^ (7/2:ℝ))) :=
  gap hm hb (power_gap (by
    have z : (2:ℝ) ≤ N := by exact_mod_cast big
    linarith only [z,twice N]))

end CutOverlaps.Components
