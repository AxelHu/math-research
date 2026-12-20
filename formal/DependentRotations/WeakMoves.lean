import DependentRotations.Variation

/-!
# The cost of products of equal-label ratios

The finite alphabet in this file represents the blocks of a single length.
Only the lower bound on each block weight is needed, so neither centering
nor the sum of the weights is assumed. Products are read from the outside.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset

variable {U E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One factor acts by the inverse of its first entry after the second. -/
def move (T : U → E ≃ₗᵢ[ℝ] E) (a : U × U) : E ≃ₗᵢ[ℝ] E :=
  (T a.2).trans (T a.1).symm

def act (T : U → E ≃ₗᵢ[ℝ] E) (l : List (U × U)) (y : E) : E :=
  l.foldr (fun u z => move T u z) y

variable [Fintype U] (T : U → E ≃ₗᵢ[ℝ] E) (p : U → ℝ)

/-- The discrepancy of the current and previous vectors after one block. -/
def cost (y z : E) : ℝ :=
  ∑ u, p u * ‖T u y - z‖ ^ 2

variable {p} {c : ℝ}

theorem cost_nonneg (hp : ∀ u, 0 ≤ p u) (y z : E) : 0 ≤ cost T p y z :=
  sum_nonneg fun u _ => mul_nonneg (hp u) (sq_nonneg _)

theorem single_move (hc : 0 < c) (hp : ∀ u, c ≤ p u) (u : U) (y z : E) :
    ‖T u y - z‖ ≤ Real.sqrt (cost T p y z) / Real.sqrt c := by
  have ht : c * ‖T u y - z‖ ^ 2 ≤ cost T p y z := by
    refine (mul_le_mul_of_nonneg_right (hp u) (sq_nonneg _)).trans ?_
    exact single_le_sum (f := fun a => p a * ‖T a y - z‖ ^ 2)
      (fun a _ => mul_nonneg (hc.le.trans (hp a)) (sq_nonneg _)) (mem_univ u)
  rw [le_div_iff₀ (Real.sqrt_pos_of_pos hc), mul_comm]
  simpa only [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt ht

theorem move_bound (hc : 0 < c) (hp : ∀ u, c ≤ p u) (u : U × U) (y z : E) :
    ‖move T u y - y‖ ≤ 2 * (Real.sqrt (cost T p y z) / Real.sqrt c) := by
  have ht := dist_triangle (T u.2 y) z (T u.1 y)
  simp only [dist_eq_norm] at ht
  rw [norm_sub_rev z] at ht
  rw [← (T u.1).norm_map (move T u y - y), map_sub]
  change ‖T u.1 ((T u.1).symm (T u.2 y)) - T u.1 y‖ ≤ _
  rw [LinearIsometryEquiv.apply_symm_apply, two_mul]
  exact ht.trans (add_le_add (single_move T hc hp u.2 y z) (single_move T hc hp u.1 y z))

theorem act_bound (hc : 0 < c) (hp : ∀ u, c ≤ p u) (l : List (U × U)) (y z : E) :
    ‖act T l y - y‖ ≤ (l.length : ℝ) *
      (2 * (Real.sqrt (cost T p y z) / Real.sqrt c)) := by
  induction l with
  | nil => simp [act]
  | cons u l ih =>
    have h := dist_triangle (move T u (act T l y)) (move T u y) y
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] at h
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact h.trans (add_le_add ih (move_bound T hc hp u y z))

/-- The same bound for all products of length at most M. -/
theorem net_move_bound (hc : 0 < c) (hp : ∀ u, c ≤ p u) {M : ℕ}
    (l : List (U × U)) (hlen : l.length ≤ M) (y z : E) :
    ‖act T l y - y‖ ≤ 2 * (M : ℝ) / Real.sqrt c * Real.sqrt (cost T p y z) := by
  refine (act_bound T hc hp l y z).trans ?_
  have ht : (l.length : ℝ) ≤ M := by exact_mod_cast hlen
  refine (mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 2 * (Real.sqrt (cost T p y z) / Real.sqrt c) by positivity)).trans_eq ?_
  ring

end DependentRotations.Mixing
