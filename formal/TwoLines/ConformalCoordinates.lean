import TwoLines.ConformalCase
import TwoLines.CellWindows
import TwoLines.Regularity

/-!
# Planar conformal coordinates and conjugation on the actual image

Conformality means a nonzero multiple of a linear isometry. In two
real dimensions its normalized derivative is an orthogonal equivalence.
The coordinate inverse is used only at points of the coordinate image.
-/

namespace TwoLines

noncomputable section

open Set
open scoped NNReal

set_option backward.isDefEq.respectTransparency false in
theorem normalized_orthogonal {g : ℂ → ℂ} {z : ℂ} (h : ConformalAt g z) :
    0 < ‖fderiv ℝ g z‖ ∧ ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ,
      ∀ v, e v = ‖fderiv ℝ g z‖⁻¹ • fderiv ℝ g z v := by
  have hc := conformalAt_iff_isConformalMap_fderiv.mp h
  have hp := norm_pos_iff.mpr hc.ne_zero
  let A := ‖fderiv ℝ g z‖⁻¹ • fderiv ℝ g z
  have hn (v : ℂ) : ‖A v‖ = ‖v‖ := by
    have he : ‖fderiv ℝ g z v‖ = ‖fderiv ℝ g z‖ * ‖v‖ := by
      obtain ⟨c, -, L, hL⟩ := hc
      rw [hL, ContinuousLinearMap.smul_apply, norm_smul, norm_smul,
        L.norm_toContinuousLinearMap, mul_one]
      exact congrArg _ (L.norm_map v)
    rw [show A v = ‖fderiv ℝ g z‖⁻¹ • fderiv ℝ g z v from rfl,
      norm_smul_of_nonneg (inv_nonneg.mpr hp.le), he, inv_mul_cancel_left₀ hp.ne']
  let T : ℂ →ₗᵢ[ℝ] ℂ := ⟨A.toLinearMap, hn⟩
  have hs : Function.Surjective T :=
    LinearMap.surjective_of_injective (f := T.toLinearMap) T.injective
  exact ⟨hp, LinearIsometryEquiv.ofSurjective T hs, fun _ => rfl⟩

structure ConformalCoordinate (g : ℂ → ℂ) : Prop where
  injective : InjOn g U
  self : MapsTo g U U
  smooth : ContDiffOn ℝ 1 g U
  conformal : ∀ z ∈ U, ConformalAt g z
  holder : ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α (fderiv ℝ g) U

def AffineOnImage (g h : ℂ → ℂ) : Prop :=
  ∃ (A : ℂ →L[ℝ] ℂ) (b : ℂ), ∀ w ∈ g '' U,
    g (h (Function.invFunOn g U w)) = A w + b

theorem affineOnImage_iff {g h : ℂ → ℂ} (hg : InjOn g U) :
    AffineOnImage g h ↔ ∃ (A : ℂ →L[ℝ] ℂ) (b : ℂ), ∀ z ∈ U, g (h z) = A (g z) + b := by
  constructor
  · rintro ⟨A, b, he⟩
    refine ⟨A, b, fun z hz => ?_⟩
    simpa only [hg.leftInvOn_invFunOn hz] using he _ (mem_image_of_mem _ hz)
  · rintro ⟨A, b, he⟩
    refine ⟨A, b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hg.leftInvOn_invFunOn hz, he _ hz]

def TotallyNonlinear {I : Type*} (F : I → ℂ → ℂ) : Prop :=
  ∀ g : ℂ → ℂ, ConformalCoordinate g → ∃ i, ¬ AffineOnImage g (F i)

variable {N : ℕ} [NeZero N]

theorem branch_coordinate (i : Letter N) : ConformalCoordinate (f i) where
  injective := (f_injOn i).mono U_subset_box
  self := fun _ hz => f_mem_U i (U_subset_box hz)
  smooth := (f_contDiffOn i).mono U_subset_box
  conformal := fun _ hz => f_conformalAt i (U_subset_box hz)
  holder := by
    obtain ⟨C, hC⟩ := f_fderiv_lipschitz i
    exact ⟨C, 1, zero_lt_one, (hC.mono U_subset_box).holderOnWith⟩

theorem branch_square_contraction (i : Letter N) {x y : ℂ} (hx : x ∈ box) (hy : y ∈ box) :
    maxDist (f i x) (f i y) ≤ 1/10 * maxDist x y := by
  have hd := (f_lipschitzOnWith i).dist_le_mul x hx y hy
  rw [dist_eq_norm, dist_eq_norm] at hd
  norm_num at hd
  have hr := norm_le_window (show y ∈ window x (maxDist x y) from le_refl (maxDist x y))
  linarith [maxDist_le_norm (f i x) (f i y)]

theorem system_totally_nonlinear (N : ℕ) [NeZero N] :
    TotallyNonlinear (f (N := N)) := by
  intro g hg
  obtain ⟨i, hi⟩ := totally_nonlinear N g hg.conformal
  exact ⟨i, fun ha => hi ((affineOnImage_iff hg.injective).mp ha)⟩

end
end TwoLines
