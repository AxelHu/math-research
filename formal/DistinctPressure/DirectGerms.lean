import DistinctPressure.DirectSpectrum
import DistinctPressure.DirectTaylor

/-! We work with restrictions and arbitrary analytic representatives.
The representatives need not depend linearly on vectors away from K. -/

noncomputable section

open Set Module

namespace DistinctPressure

structure GermFields (K : Set ℝ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  read : V →ₗ[ℝ] (K → ℝ)
  faithful : Function.Injective read
  f : V → ℝ → ℝ
  analytic : ∀ v, AnalyticOnNhd ℝ (f v) K
  agree : ∀ v (x : K), read v x = f v x

namespace GermFields

variable {K : Set ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V] (G : GermFields K V)

def restrict (E : Submodule ℝ V) : GermFields K E where
  read := G.read.comp E.subtype
  faithful := G.faithful.comp Subtype.val_injective
  f v := G.f v
  analytic v := G.analytic v
  agree v := G.agree v

def jet (hu : UniqueDiffOn ℝ K) (hz : (0 : ℝ) ∈ K) (j : ℕ) : Dual ℝ V where
  toFun v := iteratedDeriv j (G.f v) 0
  map_add' v w := by
    have h : EqOn (G.f (v + w)) (G.f v + G.f w) K := by
      intro x hx
      simpa only [G.agree, Pi.add_apply] using congrFun (map_add G.read v w) (⟨x,hx⟩ : K)
    have hv := G.analytic v 0 hz
    have hw := G.analytic w 0 hz
    exact (jets_of_eqOn hu hz (G.analytic _ 0 hz) (hv.add hw) h j).trans
      (iteratedDeriv_add hv.contDiffAt hw.contDiffAt)
  map_smul' c v := by
    have h : EqOn (G.f (c • v)) (fun x => c * G.f v x) K := by
      intro x hx
      simpa only [G.agree, Pi.smul_apply, smul_eq_mul] using
        congrFun (map_smul G.read c v) (⟨x,hx⟩ : K)
    have ha : AnalyticAt ℝ (fun x => c * G.f v x) 0 :=
      analyticAt_const.mul (G.analytic v 0 hz)
    exact (jets_of_eqOn hu hz (G.analytic _ 0 hz) ha h j).trans
      (iteratedDeriv_const_mul_field c (G.f v))

theorem jet_separates (hc : IsPreconnected K) (hu : UniqueDiffOn ℝ K)
    (hz : (0 : ℝ) ∈ K) (v : V) (h : ∀ j, G.jet hu hz j v = 0) : v = 0 := by
  have he : EqOn (G.f v) (fun x : ℝ => (0 : ℝ)) K := by
    apply eqOn_of_jets hc hz (G.analytic v) (fun _ _ => analyticAt_const)
    intro j
    change iteratedDeriv j (G.f v) 0 = _
    have hj : iteratedDeriv j (G.f v) 0 = 0 := h j
    simp [hj]
  apply G.faithful
  ext x
  rw [map_zero, G.agree]
  exact he x.property

theorem jet_dilation (hu : UniqueDiffOn ℝ K) (hz : (0 : ℝ) ∈ K)
    (S : V →ₗ[ℝ] V) (a : ℝ) (hs : ∀ v x, x ∈ K → G.f (S v) x = G.f v (a*x) / a)
    (j : ℕ) (v : V) : G.jet hu hz j (S v) = (a ^ j / a) * G.jet hu hz j v := by
  have ha : AnalyticAt ℝ (G.f v) (a * 0) := by simpa using G.analytic v 0 hz
  have hb : AnalyticAt ℝ (fun t => G.f v (a*t) * a⁻¹) 0 :=
    (ha.comp (f := fun t => a * t) (analyticAt_const.mul analyticAt_id)).mul analyticAt_const
  have he : EqOn (G.f (S v)) (fun t => G.f v (a*t) * a⁻¹) K := by
    intro x hx
    rw [hs v x hx, div_eq_mul_inv]
  change iteratedDeriv j (G.f (S v)) 0 = a ^ j / a * iteratedDeriv j (G.f v) 0
  rw [jets_of_eqOn hu hz (G.analytic _ 0 hz) hb he j, iteratedDeriv_mul_const_field,
    iteratedDeriv_dilation a ha, mul_zero, div_eq_mul_inv]
  ring

theorem dilation_coordinates [FiniteDimensional ℝ V] (hc : IsPreconnected K)
    (hu : UniqueDiffOn ℝ K) (hz : (0 : ℝ) ∈ K) (S : V →ₗ[ℝ] V)
    (a : ℝ) (ha : a ≠ 0) (ha' : |a| < 1)
    (hs : ∀ v x, x ∈ K → G.f (S v) x = G.f v (a*x) / a) :
    ∃ A : Finset ℕ, (∀ j, j ∈ A ↔ G.jet hu hz j ≠ 0) ∧
      ∀ b : ℕ → ℝ, ∃ v, ∀ j, G.jet hu hz j v = if j ∈ A then b j else 0 := by
  apply coordinates_of_eigenfunctionals S (G.jet hu hz) (fun j => a ^ j / a) _
    (G.jet_dilation hu hz S a hs) (G.jet_separates hc hu hz)
  intro i j h
  have he : a ^ i = a ^ j := (div_left_inj' ha).mp h
  apply (pow_right_strictAnti₀ (abs_pos.mpr ha) ha').injective
  simpa only [abs_pow] using congrArg abs he

end GermFields

end DistinctPressure
