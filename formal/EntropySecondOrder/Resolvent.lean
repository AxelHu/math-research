import EntropySecondOrder.Frame
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# A resolvent of a positive contraction

All scalar parameters here are positive. In particular the formulas are
valid on both sides of the initial parameter r = 1.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Contraction

variable [FiniteDimensional ℝ E] {K : E →L[ℝ] E} {r : ℝ}

def pencil (K : E →L[ℝ] E) (r : ℝ) := (1 : E →L[ℝ] E) - (1-r) • K

def resolvent (K : E →L[ℝ] E) (r : ℝ) := Ring.inverse (pencil K r)

def adjust (K : E →L[ℝ] E) (r : ℝ) := r • (K * resolvent K r)

theorem isUnit (h : Contraction K) (hr : 0 < r) : IsUnit (pencil K r) := by
  have hi : Function.Injective (pencil K r) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h₀ : ⟪v,pencil K r v⟫ = 0 := by rw [hv,inner_zero_right]
    simp only [pencil, ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply,inner_sub_right,real_inner_smul_right] at h₀
    have he : ⟪v,K v⟫ = 0 := by
      apply le_antisymm _ (h.nonneg v)
      by_contra! ha
      linarith only [h₀,h.upper v,mul_pos hr ha]
    have H : ⟪v,v⟫ = 0 := by rw [he,mul_zero,sub_zero] at h₀; exact h₀
    exact inner_self_eq_zero.mp H
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi,(LinearMap.injective_iff_surjective (f := (pencil K r).toLinearMap)).mp hi⟩

theorem solve (h : Contraction K) (hr : 0 < r) (z : E) :
    resolvent K r z - (1-r) • K (resolvent K r z) = z := by
  have he := Ring.mul_inverse_cancel _ (h.isUnit hr)
  exact congrArg (fun A : E →L[ℝ] E => A z) he

theorem solve_right (h : Contraction K) (hr : 0 < r) (z : E) :
    resolvent K r (z - (1-r) • K z) = z :=
  congrArg (fun A : E →L[ℝ] E => A z) (Ring.inverse_mul_cancel _ (h.isUnit hr))

theorem resolvent_commute (h : Contraction K) (hr : 0 < r) (z : E) :
    resolvent K r (K z) = K (resolvent K r z) := by
  have h₁ := congrArg K (h.solve hr z)
  simp only [map_sub,map_smul] at h₁
  exact (congrArg (resolvent K r) h₁).symm.trans (h.solve_right hr _)

theorem resolvent_symm (h : Contraction K) (hr : 0 < r) (u v : E) :
    ⟪resolvent K r u,v⟫ = ⟪u,resolvent K r v⟫ := by
  have h₁ := congrArg (fun y => ⟪y,resolvent K r v⟫) (h.solve hr u)
  have h₂ := congrArg (fun y => ⟪resolvent K r u,y⟫) (h.solve hr v)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,h.symm] at h₁ h₂
  exact h₂.symm.trans h₁

omit [FiniteDimensional ℝ E] in
theorem adjust_apply (K : E →L[ℝ] E) (r : ℝ) (z : E) :
    adjust K r z = r • K (resolvent K r z) := rfl

theorem adjusted (h : Contraction K) (hr : 0 < r) : Contraction (adjust K r) := by
  constructor
  · intro u v
    rw [adjust_apply,adjust_apply,real_inner_smul_left,real_inner_smul_right,h.symm,
      h.resolvent_symm hr,h.resolvent_commute hr]
  · intro v
    let u := resolvent K r v
    have H : ⟪u - (1-r) • K u,K u⟫ = ⟪v,K u⟫ := by rw [show u - _ = v from h.solve hr v]
    rw [inner_sub_left,real_inner_smul_left] at H
    rw [adjust_apply, real_inner_smul_right,real_inner_smul_left,real_inner_smul_right]
    change r*(r*⟪K u,K u⟫) ≤ r*⟪v,K u⟫
    exact mul_le_mul_of_nonneg_left (by linarith only [H,h.square u]) hr.le

omit [FiniteDimensional ℝ E] in
theorem adjust_one (K : E →L[ℝ] E) : adjust K 1 = K := by
  simp [adjust,resolvent,pencil]

theorem adjust_pos (h : Contraction K) (hr : 0 < r) {z : E} (hz : 0 < ⟪z,K z⟫) :
    0 < ⟪z,adjust K r z⟫ := by
  by_contra! hl
  have hn := ((h.adjusted hr).square z).trans hl
  have he := inner_self_eq_zero.mp (le_antisymm hn real_inner_self_nonneg)
  rw [adjust_apply,smul_eq_zero] at he
  have hk := he.resolve_left hr.ne'
  have hs := h.solve hr z
  rw [hk,smul_zero,sub_zero] at hs
  rw [hs] at hk
  rw [hk,inner_zero_right] at hz
  exact hz.false

end Contraction

end EntropySecondOrder
