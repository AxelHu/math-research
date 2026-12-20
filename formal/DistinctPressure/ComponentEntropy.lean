import DistinctPressure.Resolution
import DistinctPressure.CollisionSum

/-!
# Entropy and number of the occupied classes

Both profiles belong to a fixed finite metric support. They are computed
from the probabilities of the actual points, without choices of transition
kernels or thresholds for the last separating scale.
-/

noncomputable section
namespace DistinctPressure.Scale

open Finset CollisionSum
open scoped Classical

variable {X : Type*} [MetricSpace X] [Fintype X] {p : X → ℝ} {R : ℝ}

def score (p : X → ℝ) (R x : ℝ) : ℝ :=
  entropy p (part R x)

def count (X : Type*) [MetricSpace X] [Fintype X] (R x : ℝ) : ℝ :=
  (occupied (part (X := X) R x) : ℝ) - 1

theorem score_mono (hp : ∀ u, 0 < p u) (hR : 0 < R) : Monotone (score p R) :=
  fun _ _ hxy => entropy_mono hp fun _ _ => part_nested hR hxy

theorem score_exact (p : X → ℝ) (R : ℝ) :
    ∃ t : ℝ, ∀ x, t ≤ x → score p R x = entropy p id := by
  obtain ⟨t, ht⟩ := part_exact (X := X) R
  refine ⟨t, fun x hx => entropy_same p fun _ _ => ?_⟩
  exact (ht x hx).eq_iff

theorem score_bounds (hp : ∀ u, 0 < p u) (hpt : ∑ u, p u = 1) (R x : ℝ) :
    0 ≤ score p R x ∧ score p R x ≤ entropy p id := by
  have hzero : entropy p (fun _ => ()) = 0 := by
    simp [entropy, mass, hpt]
  constructor
  · rw [← hzero]
    exact entropy_mono hp fun _ _ _ => rfl
  · exact entropy_mono hp fun _ _ he => congrArg (part R x) he

theorem count_lower [Nonempty X] (R x : ℝ) : 0 ≤ count X R x := by
  unfold count
  exact sub_nonneg.mpr (by exact_mod_cast occupied_pos (part (X := X) R x))

theorem count_upper (R x : ℝ) : count X R x ≤ (Fintype.card X : ℝ) - 1 := by
  unfold count
  exact sub_le_sub_right (by exact_mod_cast occupied_le (part (X := X) R x)) _

theorem price_step (p : X → ℝ) {x r e : ℝ} (hR : 0 < R) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (he : 0 ≤ e)
    (h : conditional p (part R x) (part R (2 * x)) ≤ r + e) :
    score p R (2 * x) - score p R x ≤ r + e * (count X R (2 * x) - count X R x) := by
  have hd : x ≤ 2 * x := by linarith only [hx]
  have hh := refinement_charge p (part_parent hR hd) hr he h
  unfold score count
  rw [sub_sub_sub_cancel_right, mul_comm e]
  exact hh

end DistinctPressure.Scale
