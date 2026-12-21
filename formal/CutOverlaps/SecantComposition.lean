import CutOverlaps.RelativeDistortion

/-! The secant, with the derivative as its diagonal value,
obeys an exact chain rule, including coinciding images. -/

noncomputable section
namespace CutOverlaps.Distortion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f g : 𝕜 → 𝕜} {x y : 𝕜}

theorem secant_mul (f : 𝕜 → 𝕜) (x y : 𝕜) :
    (y-x)*dslope f x y = f y - f x := sub_smul_dslope f x y

theorem distance (f : 𝕜 → 𝕜) (x y : 𝕜) :
    dist y x * ‖dslope f x y‖ = dist (f y) (f x) := by
  rw [dist_eq_norm,←norm_mul,secant_mul,dist_eq_norm]

theorem chain (outer : DifferentiableAt 𝕜 g (f x)) (inner : DifferentiableAt 𝕜 f x) :
    dslope (g ∘ f) x y = dslope g (f x) (f y) * dslope f x y := by
  by_cases same : y = x
  · subst y
    simp only [dslope_same,deriv_comp x outer inner]
  apply mul_left_cancel₀ (sub_ne_zero.mpr same)
  rw [secant_mul,mul_comm (dslope g _ _),←mul_assoc,secant_mul,secant_mul]
  rfl

theorem identity (x y : 𝕜) : dslope id x y = 1 := by
  by_cases same : y = x
  · subst y
    simp
  apply mul_left_cancel₀ (sub_ne_zero.mpr same)
  rw [secant_mul,mul_one]
  rfl

theorem to_secant {C : ℝ} (bound : ‖f y - f x - (y-x)*deriv f x‖ ≤ C*dist y x)
    (nn : 0 ≤ C) : ‖dslope f x y-deriv f x‖ ≤ C := by
  by_cases same : y = x
  · subst y
    simpa using nn
  apply le_of_mul_le_mul_left _ (dist_pos.mpr same)
  rw [dist_eq_norm,←norm_mul,mul_sub,secant_mul,mul_comm _ C,←dist_eq_norm y x]
  exact bound

end CutOverlaps.Distortion
