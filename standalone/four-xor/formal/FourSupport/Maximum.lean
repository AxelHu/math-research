module

public import FourSupport.Block

@[expose] public section

/-!
# Finding a positive eigenvalue by a variational argument

A positive value of a Hermitian form on the unit sphere gives a positive
maximum. At a maximizer the positive form rI − B vanishes, so its
operator kills the maximizer. This proof uses neither diagonalization
nor a choice of basis of eigenvectors.
-/

noncomputable section

namespace FourSupport

open FourGame Module.End
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X]

def ray (B : Operator X) (v : Space X) : ℝ := (⟪v,B v⟫_ℂ).re

theorem ray_smul (B : Operator X) (t : ℝ) (v : Space X) :
    ray B ((t : ℂ) • v) = t^2 * ray B v := by
  rw [ray,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,ray,sq,mul_assoc]

theorem ray_diff (B : Operator X) (r : ℝ) (v : Space X) :
    ray ((r : ℂ) • LinearMap.id - B) v = r * ‖v‖ ^ 2 - ray B v := by
  rw [ray,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,inner_sub_right,
    inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,ray]
  have hh : (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hh]

theorem ray_cross (B : Operator X) (hs : B.IsSymmetric) (t : ℝ) (y v : Space X) :
    ray B (y + (t : ℂ) • v) = ray B y + 2*t*(⟪y,B v⟫_ℂ).re + t^2 * ray B v := by
  have hc : (⟪v,B y⟫_ℂ).re = (⟪y,B v⟫_ℂ).re := by
    rw [← hs, ← inner_conj_symm,Complex.conj_re]
  simp only [ray,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.add_re,Complex.conj_ofReal,Complex.re_ofReal_mul,hc]
  ring

theorem ray_zero (B : Operator X) (hs : B.IsSymmetric) (hp : ∀ y, 0 ≤ ray B y)
    {v : Space X} (hz : ray B v = 0) : B v = 0 := by
  by_contra hn
  have hy : 0 < ‖B v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  let t := (-ray B (B v) - 1) / (2 * ‖B v‖ ^ 2)
  have he : 2 * t * ‖B v‖ ^ 2 = -ray B (B v) - 1 := by
    rw [mul_comm 2, mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  have hi : (⟪B v,B v⟫_ℂ).re = ‖B v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hneg := hp (B v + (t : ℂ) • v)
  rw [ray_cross B hs, hz, hi, he, mul_zero,add_zero] at hneg
  linarith

theorem ray_bound (B : Operator X) (r : ℝ) (h : ∀ v, ‖v‖ = 1 → ray B v ≤ r)
    (v : Space X) : ray B v ≤ r * ‖v‖^2 := by
  by_cases hv : v = 0
  · simp [hv,ray]
  have hn := norm_ne_zero_iff.mpr hv
  have hw : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
    rw [Complex.ofReal_inv]
    exact norm_smul_inv_norm (𝕜 := ℂ) hv
  have he := h _ hw
  rw [ray_smul,inv_pow,← div_eq_inv_mul] at he
  exact (div_le_iff₀ (sq_pos_of_ne_zero hn)).mp he

theorem positive_maximum (B : Operator X) (hs : B.IsSymmetric)
    (u : Space X) (hu : ‖u‖ = 1) (hp : 0 < ray B u) :
    ∃ r : ℝ, 0 < r ∧ HasEigenvalue B (r : ℂ) := by
  have hc : Continuous (ray B) :=
    Complex.continuous_re.comp (continuous_id.inner B.continuous_of_finiteDimensional)
  obtain ⟨v,hv,hm⟩ := (isCompact_sphere (0 : Space X) 1).exists_isMaxOn
    ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩ hc.continuousOn
  have hv1 := mem_sphere_zero_iff_norm.mp hv
  let r := ray B v
  have hmax (y) (hy : ‖y‖ = 1) : ray B y ≤ r := hm (mem_sphere_zero_iff_norm.mpr hy)
  let C : Operator X := (r : ℂ) • LinearMap.id - B
  have hc' : C.IsSymmetric :=
    (LinearMap.IsSymmetric.smul (Complex.conj_ofReal r) LinearMap.IsSymmetric.id).sub hs
  have hpos (y) : 0 ≤ ray C y := by
    unfold C
    rw [ray_diff]
    exact sub_nonneg.mpr (ray_bound B r hmax y)
  have hz : ray C v = 0 := by
    unfold C
    rw [ray_diff,hv1,one_pow,mul_one]
    exact sub_self r
  have hcv := ray_zero C hc' hpos hz
  change (r : ℂ) • v - B v = 0 at hcv
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv1.trans_ne one_ne_zero)
  refine ⟨r,hp.trans_le (hmax u hu),hasEigenvalue_iff.mpr ?_⟩
  exact (Submodule.ne_bot_iff _).mpr ⟨v,mem_eigenspace_iff.mpr
    (sub_eq_zero.mp hcv).symm,hn⟩

end FourSupport
