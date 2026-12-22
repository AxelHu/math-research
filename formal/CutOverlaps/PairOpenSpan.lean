import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.Complex.Basic

/-! Full real affine span of a family of points in the plane can
be tested by real lines through any one chosen point. -/

noncomputable section
open Set
namespace RealMultipliers

private theorem generate {u v : ℂ} (nz : u ≠ 0) (off : (u⁻¹ * v).im ≠ 0)
    (z : ℂ) : ∃ a b : ℝ, z = a • u + b • v := by
  let w := u⁻¹ * z
  let t := u⁻¹ * v
  let b := w.im / t.im
  refine ⟨w.re - b*t.re,b,?_⟩
  apply mul_left_cancel₀ (inv_ne_zero nz)
  rw [mul_add,Complex.real_smul,Complex.real_smul,mul_left_comm u⁻¹,
    inv_mul_cancel₀ nz,mul_one,mul_left_comm u⁻¹]
  change w = ((w.re-b*t.re:ℝ):ℂ) + (b:ℂ)*t
  have same : b*t.im = w.im := div_mul_cancel₀ _ off
  apply Complex.ext
  · simp
  simp [same]

private def lineKernel (d : ℂ) : Submodule ℝ ℂ where
  carrier := {z | (d*z).im = 0}
  zero_mem' := by simp
  add_mem' := by
    intro z w hz hw
    change (d*z).im = 0 at hz
    change (d*w).im = 0 at hw
    change (d*(z+w)).im = 0
    rw [mul_add,Complex.add_im,hz,hw,zero_add]
  smul_mem' := by
    intro a z hz
    change (d*z).im = 0 at hz
    change (d*(a • z)).im = 0
    rw [Complex.real_smul,mul_left_comm]
    simp [hz]

theorem line_iff {ι : Type*} (p : ι → ℂ) (i : ι) :
    affineSpan ℝ (range p) ≠ ⊤ ↔ ∃ d : ℂ, d ≠ 0 ∧ ∀ j, (d * (p j-p i)).im = 0 := by
  rw [ne_eq,AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ ℂ ℂ
    (show (range p).Nonempty from ⟨_,mem_range_self i⟩),
    vectorSpan_range_eq_span_range_vsub_right ℝ p i]
  change Submodule.span ℝ (range fun j => p j-p i) ≠ ⊤ ↔ _
  constructor
  · intro proper
    by_cases same : ∀ j, p j = p i
    · exact ⟨1,one_ne_zero,fun j => by rw [same j]; simp⟩
    obtain ⟨j,diff⟩ := not_forall.mp same
    have nz := sub_ne_zero.mpr diff
    refine ⟨(p j-p i)⁻¹,inv_ne_zero nz,fun k => ?_⟩
    by_contra off
    apply proper
    apply top_unique
    intro z _
    obtain ⟨a,b,eq⟩ := generate nz off z
    rw [eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k)))
  rintro ⟨d,nz,all⟩ top
  have sub : Submodule.span ℝ (range fun j => p j-p i) ≤ lineKernel d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact all j
  rw [top] at sub
  have impossible : (d * (Complex.I / d)).im = 0 := sub (Submodule.mem_top)
  rw [mul_div_cancel₀ _ nz,Complex.I_im] at impossible
  exact one_ne_zero impossible

end RealMultipliers
