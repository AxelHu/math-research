import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Spherical obstruction and the weighted angle problem

The first estimate uses only a state, a family preserving its ambient
real inner product, and one product taking the state to its antipode.
The separate word module derives that last condition from local data.
-/

noncomputable section

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace KleinCorrelations

variable {X : Type*}

/-- Conditional loss in the angular parametrization of an XOR clause. -/
def penalty (d : ℝ) : ℝ := sin (d / 2) ^ 2

lemma penalty_eq (d : ℝ) : penalty d = (1 - cos d) / 2 := by
  rw [penalty, sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

lemma penalty_mono {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ π) (hst : s ≤ t) :
    penalty s ≤ penalty t := by
  rw [penalty_eq, penalty_eq]
  linarith [cos_le_cos_of_nonneg_of_le_pi hs ht hst]

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All maps here act on the same real inner product space. -/
def Preserves (A : Module.End ℝ E) : Prop := ∀ u v, ⟪A u, A v⟫ = ⟪u, v⟫

lemma Preserves.norm {A : Module.End ℝ E} (h : Preserves A) (u : E) :
    ‖A u‖ = ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (A u)), ← real_inner_self_eq_norm_sq, h,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]

lemma Preserves.angle_eq {A : Module.End ℝ E} (h : Preserves A) (u v : E) :
    angle (A u) (A v) = angle u v := by
  rw [angle, angle, h, h.norm, h.norm]

/-- The angular triangle inequality, accumulated along a product path. -/
theorem path_angle (U : X → Module.End ℝ E) (hU : ∀ x, Preserves (U x))
    (v : E) (hv : v ≠ 0) (w : List X) :
    angle v ((w.map U).prod v) ≤ (w.map fun x => angle v (U x v)).sum := by
  induction w with
  | nil => simp [angle_self hv]
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine (angle_le_angle_add_angle v (U x v) (U x ((w.map U).prod v))).trans ?_
    rw [(hU x).angle_eq]
    exact add_le_add_right ih _

/-- A product taking a unit vector to its antipode has angular length at least π. -/
theorem antipodal (U : X → Module.End ℝ E) (hU : ∀ x, Preserves (U x))
    (v : E) (hv : ‖v‖ = 1) (w : List X) (hend : (w.map U).prod v = -v) :
    π ≤ (w.map fun x => angle v (U x v)).sum := by
  have hn : v ≠ 0 := by
    intro hz
    simp [hz] at hv
  simpa only [hend, angle_self_neg_of_nonzero hn] using path_angle U hU v hn w

lemma penalty_angle (v : E) (hv : ‖v‖ = 1) {A : Module.End ℝ E} (h : Preserves A) :
    penalty (angle v (A v)) = (1 - ⟪v, A v⟫) / 2 := by
  rw [penalty_eq, cos_angle, h.norm, hv, mul_one, div_one]

end Operators

variable [Fintype X]

/-- Weighted angular loss. Nonnegative weights need not be normalized. -/
def cost (μ d : X → ℝ) : ℝ := ∑ x, μ x * penalty (d x)

def budget (m : X → ℕ) (d : X → ℝ) : ℝ := ∑ x, (m x : ℝ) * d x

def admissible (m : X → ℕ) : Set (X → ℝ) :=
  {d | (∀ x, d x ∈ Set.Icc (0 : ℝ) π) ∧ budget m d = π}

lemma budget_scale (m : X → ℕ) (d : X → ℝ) (t : ℝ) :
    budget m (fun x => t * d x) = t * budget m d := by
  simp only [budget, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Reduce excess angular length, without increasing a single penalty. -/
lemma shrink (m : X → ℕ) (d : X → ℝ) (hb : π ≤ budget m d)
    (hd : ∀ x, d x ∈ Set.Icc (0 : ℝ) π) :
    ∃ e ∈ admissible m, ∀ x, penalty (e x) ≤ penalty (d x) := by
  have hp : 0 < budget m d := Real.pi_pos.trans_le hb
  let t := π / budget m d
  have ht : 0 ≤ t := div_nonneg Real.pi_pos.le hp.le
  have ht' : t ≤ 1 := (div_le_one hp).mpr hb
  have h (x : X) : 0 ≤ t * d x ∧ t * d x ≤ d x :=
    ⟨mul_nonneg ht (hd x).1, mul_le_of_le_one_left (hd x).1 ht'⟩
  refine ⟨fun x => t * d x, ⟨fun x => ⟨(h x).1, (h x).2.trans (hd x).2⟩, ?_⟩, ?_⟩
  · rw [budget_scale, div_mul_cancel₀ _ hp.ne']
  · exact fun x => penalty_mono (h x).1 (hd x).2 (h x).2

end KleinCorrelations
