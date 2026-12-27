import PowerCrust.Maps3
import SparseMarkers.PlaneMaps
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp

/-!
# A global derivative bound for the analytic plane example

The derivative of the cubic observation is a quadratic polynomial
in the bounded scalar observation of the two-map spatial example.
-/

noncomputable section

namespace IsolatedClusters.Plane

open SparseMarkers

def slope (t : ℝ) := 3 * PowerCrust.φ t - 2 * PowerCrust.φ t ^ 2

theorem cubic_derivative (t : ℝ) : HasDerivAt φ (slope t) t := by
  have hd := (hasDerivAt_pow 3 t).fun_div
    (HasDerivAt.const_add 1 (hasDerivAt_pow 2 t))
    (show 1 + t ^ 2 ≠ 0 by positivity)
  convert hd using 1
  unfold slope PowerCrust.φ
  norm_num
  field_simp

theorem slope_lip (x y : ℝ) : |slope x - slope y| ≤ 3 * |x - y| := by
  have hf : |3 - 2 * (PowerCrust.φ x + PowerCrust.φ y)| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [PowerCrust.φbounds x, PowerCrust.φbounds y]
  rw [show slope x - slope y = (3 - 2 * (PowerCrust.φ x + PowerCrust.φ y)) *
    (PowerCrust.φ x - PowerCrust.φ y) by unfold slope; ring, abs_mul]
  exact mul_le_mul hf (PowerCrust.φ_lip _ _) (abs_nonneg _) (by norm_num)

private def dx : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
private def dy : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem A_derivative (i : ℝ) (z : E) :
    HasFDerivAt (A i) ((r • dx).prod (r ^ 6 • dy)) z := by
  have hx : HasFDerivAt Prod.fst dx z := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd dy z := hasFDerivAt_snd
  exact ((hx.const_smul r).add_const ((1 - r) * i)).prodMk (hy.const_smul (r ^ 6))

private theorem B_derivative (c : ℝ) (z : E) :
    HasFDerivAt (B c) ((-(γ • (slope (z.1 - ξ 0) • dx + dy))).prod (γ • dx)) z := by
  have hx : HasFDerivAt Prod.fst dx z := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd dy z := hasFDerivAt_snd
  have ht := hx.sub_const (ξ 0)
  have hφ := (cubic_derivative (z.1 - ξ 0)).comp_hasFDerivAt z ht
  exact (((hφ.add hy).const_smul γ).const_sub c).prodMk
    (HasFDerivAt.const_add d (ht.const_smul γ))

private theorem B_derivative_lip (c : ℝ) (x y v : E) :
    eu (fderiv ℝ (B c) x v) (fderiv ℝ (B c) y v) ≤ 3 * γ * eu x y * eu v 0 := by
  rw [(B_derivative c x).fderiv, (B_derivative c y).fderiv]
  have hl := slope_lip (x.1 - ξ 0) (y.1 - ξ 0)
  rw [sub_sub_sub_cancel_right] at hl
  have hv : |v.1| ≤ eu v 0 := by
    simpa using (components v 0).1.trans (eu_compare v 0).1
  have he := hl.trans (mul_le_mul_of_nonneg_left
    ((components x y).1.trans (eu_compare x y).1) (by norm_num))
  have h := mul_le_mul he hv (abs_nonneg _) (by unfold eu; positivity)
  let s := slope (x.1 - ξ 0)
  let t := slope (y.1 - ξ 0)
  change eu (-(γ * (s * v.1 + v.2)), γ * v.1)
      (-(γ * (t * v.1 + v.2)), γ * v.1) ≤ _
  unfold eu
  dsimp only
  rw [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs,
    show -(γ * (s * v.1 + v.2)) - -(γ * (t * v.1 + v.2)) =
      -γ * ((s - t) * v.1) by ring, abs_mul, abs_neg, abs_of_pos γp, abs_mul]
  change γ * (|slope (x.1 - ξ 0) - slope (y.1 - ξ 0)| * |v.1|) ≤ 3 * γ * eu x y * eu v 0
  linarith [mul_le_mul_of_nonneg_left h γp.le]

/-- Global Euclidean Lipschitz continuity in the operator norm, stated on vectors. -/
theorem global_derivative (f : E → E) (hf : f ∈ maps) :
    ContDiff ℝ 1 f ∧
    ∀ x y v, eu (fderiv ℝ f x v) (fderiv ℝ f y v) ≤ 3 * γ * eu x y * eu v 0 := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun z => ((global_bounds f hf).2.1 z).contDiffAt), ?_⟩
  intro x y v
  simp only [maps, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  have ha (i : ℝ) : eu (fderiv ℝ (A i) x v) (fderiv ℝ (A i) y v) ≤ 3 * γ * eu x y * eu v 0 := by
    rw [(A_derivative i x).fderiv, (A_derivative i y).fderiv]
    simp only [eu, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, Real.sqrt_zero]
    positivity [γp]
  rcases hf with rfl | rfl | rfl | rfl
  · exact ha 0
  · exact ha 1
  · exact B_derivative_lip r x y v
  · exact B_derivative_lip (1 / 2) x y v

end IsolatedClusters.Plane
