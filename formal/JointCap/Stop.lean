import JointCap.Bind
import Mathlib.Tactic.Choose

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Family

variable {a : Family V}

theorem first_of_depth {r : ℝ} (h : ∀ i, r ≤ a.duration i)
    (n : ℕ) {t : ℝ} (ht : t ≤ n * r) : ∃ b, First a t b := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at ht
    exact ⟨_, First.halt ht⟩
  | succ n ih =>
    by_cases hz : t ≤ 0
    · exact ⟨_, First.halt hz⟩
    have he : ∀ i, ∃ b, First a (t - a.duration i) b := by
      intro i
      apply ih
      push_cast at ht
      linarith [h i]
    choose f hf using he
    exact ⟨_, First.step (lt_of_not_ge hz) f hf⟩

theorem first_exists {r : ℝ} (hr : 0 < r) (h : ∀ i, r ≤ a.duration i)
    (t : ℝ) : ∃ b, First a t b := by
  obtain ⟨n, hn⟩ := exists_nat_ge (t / r)
  exact first_of_depth h n ((div_le_iff₀ hr).mp hn)

theorem dist_step {x y : V} {t : ℝ} {i : a.I} (hu : ‖a.U i‖ ≤ 1)
    (hl : t ≤ a.duration i) :
    dist (a.atPoint i x) (a.atPoint i y) ≤ exp (-t) * dist x y := by
  rw [atPoint, atPoint, dist_add_right, dist_eq_norm, ← smul_sub, norm_smul, norm_eq_abs,
    abs_of_pos (exp_pos _), dist_eq_norm, ← map_sub]
  apply mul_le_mul (exp_le_exp.mpr (neg_le_neg hl)) _ (norm_nonneg _) (exp_pos _).le
  exact ((a.U i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hu)

theorem transport_dist {P Q : V →L[ℝ] Y} {i : a.I} (hu : ‖a.U i‖ ≤ 1) :
    dist (P.comp (a.U i)) (Q.comp (a.U i)) ≤ dist P Q := by
  rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
  exact ((P-Q).opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) hu)

end Family

end JointCap
