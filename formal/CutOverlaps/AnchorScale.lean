import CutOverlaps.SecantPrice

/-! A single scale from the reported spelling and the common bridge.
It works for every spelling in the cell at every point of the core. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.TestGeometry
open Components Angles Phase

variable {𝕜 A : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {Z : Set 𝕜} {x y : 𝕜} {b m j : ℕ}

def anchor (g : A → 𝕜 → 𝕜) (w : Word A b) (H : Word A m) (x : 𝕜) :=
  (‖deriv (product g w) x‖ * ‖deriv (product g H) x‖)⁻¹

variable (d : Distortion.Data g Z)

def outerCost := (d.maximum * (d.maximum*(d.maximum+1)))*d.maximum

theorem anchor_bounds (w : Word A b) (H : Word A m) (hx : x ∈ Z)
    (cost : d.C^(b+m) ≤ (2:ℝ)^j) :
    1 ≤ anchor g w H x ∧ anchor g w H x ≤ (2:ℝ)^j := by
  have p : 0 < ‖deriv (product g w) x‖ * ‖deriv (product g H) x‖ :=
    mul_pos (d.norm_range w hx).1 (d.norm_range H hx).1
  rw [anchor,one_le_inv₀ p,inv_le_iff_one_le_mul₀ p]
  constructor
  · exact mul_le_one₀ (d.norm_range w hx).2 (norm_nonneg _) (d.norm_range H hx).2
  rw [pow_add] at cost
  have q := one_le_mul_of_one_le_of_one_le (d.derivative_lower b (extend w) hx)
    (d.derivative_lower m (extend H) hx)
  rw [mul_mul_mul_comm] at q
  exact q.trans (mul_le_mul_of_nonneg_right cost (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem at_sites (u : Word A b) (hx : x ∈ Z) (hy : y ∈ Z) :
    Comparable d.maximum ‖deriv (product g u) y‖ ‖deriv (product g u) x‖ := by
  have a := d.derivatives b (extend u) hx hy
  exact ⟨zero_le_one.trans d.large,norm_nonneg _,norm_nonneg _,a.upper,a.lower⟩

include d in
theorem comp_deriv (u : Word A b) (H : Word A m) (hy : y ∈ Z) :
    deriv (product g u ∘ product g H) y =
      deriv (product g u) (product g H y) * deriv (product g H) y :=
  deriv_comp y (d.derivative b (extend u) (compose_invariant d.forward _ (extend H) hy))
    (d.derivative m (extend H) hy)

theorem outer_scale {w u : Word A b} (H : Word A m) (hx : x ∈ Z) (hy : y ∈ Z)
    (near : Comparable (d.maximum*(d.maximum+1))
      ‖deriv (product g u) x‖ ‖deriv (product g w) x‖) :
    Comparable (outerCost d) (anchor g w H x * ‖deriv (product g u ∘ product g H) y‖) 1 := by
  rw [comp_deriv d _ _ hy,norm_mul]
  have a := (at_sites d u hx (compose_invariant d.forward m (extend H) hy)).trans near
  exact (a.mul (at_sites d H hx hy)).normalize
    (mul_pos (d.norm_range w hx).1 (d.norm_range H hx).1)

end CutOverlaps.TestGeometry
