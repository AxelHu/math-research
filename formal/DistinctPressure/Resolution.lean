import DistinctPressure.Components
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-!
# Doubly exponential component labels

The parameter R is an upper bound for the number of actual products.
The exact separation threshold varies freely with their finite support.
-/

noncomputable section

namespace DistinctPressure.Scale

open Filter
open scoped Topology

def resolution (x : ℝ) : ℝ := (2 : ℝ) ^ x

def radius (R x : ℝ) : ℝ := (2 : ℝ) ^ (-resolution x) / R

theorem resolution_pos (x : ℝ) : 0 < resolution x :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem resolution_mono : Monotone resolution :=
  fun _ _ h => Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem resolution_square (x : ℝ) : resolution (2 * x) = resolution x ^ 2 := by
  rw [resolution, resolution, mul_comm (2 : ℝ) x,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_mul_natCast (by norm_num)]

theorem resolution_top : Tendsto resolution atTop atTop := by
  have hm : Tendsto (fun x : ℝ => Real.log 2 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr tendsto_id
  have he : resolution = Real.exp ∘ (fun x : ℝ => Real.log 2 * x) := by
    funext x
    exact Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x
  rw [he]
  exact Real.tendsto_exp_atTop.comp hm

theorem radius_pos {R : ℝ} (hR : 0 < R) (x : ℝ) : 0 < radius R x :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _) hR

theorem radius_anti {R : ℝ} (hR : 0 < R) : Antitone (radius R) := by
  intro x y h
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (resolution_mono h))) hR.le

theorem radius_zero (R : ℝ) : Tendsto (radius R) atTop (𝓝 0) := by
  have hm : Tendsto (fun x : ℝ => (2 : ℝ) ^ (-resolution x)) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_neg_atTop_atBot.comp resolution_top)
  simpa only [radius, zero_div] using hm.div_const R

variable {X : Type*} [MetricSpace X] {R x y : ℝ}

def part (R x : ℝ) : X → X := label (radius R x)

theorem part_parent (hR : 0 < R) (h : x ≤ y) (u : X) :
    part R x u = part R x (part R y u) := parent_label (radius_anti hR h) u

theorem part_nested (hR : 0 < R) (h : x ≤ y) {u v : X}
    (he : part R y u = part R y v) : part R x u = part R x v := by
  rw [part_parent hR h u, part_parent hR h v, he]

theorem part_separation {u v : X} (he : part R x u ≠ part R x v) :
    radius R x < dist u v :=
  lt_of_not_ge (fun h => he (close_label h))

variable [Fintype X]

theorem part_diameter (hR : 0 < R) (hcard : Fintype.card X ≤ R) {u v : X}
    (he : part R x u = part R x v) :
    dist u v ≤ (2 : ℝ) ^ (-resolution x) := by
  have hr := radius_pos hR x
  apply (label_diameter hr.le he).trans
  apply (mul_le_mul_of_nonneg_right hcard hr.le).trans
  rw [radius, mul_div_cancel₀ _ hR.ne']

theorem part_exact (R : ℝ) :
    ∃ t : ℝ, ∀ x, t ≤ x → Function.Injective (part (X := X) R x) :=
  eventually_atTop.1 (labels_eventually_exact (radius_zero R))

end DistinctPressure.Scale
