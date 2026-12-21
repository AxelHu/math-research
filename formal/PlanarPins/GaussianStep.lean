import PlanarPins.GaussianTail

/-! One annular trace estimate advances the Gaussian width and deletes a cutoff. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace
namespace Packet

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (P : Packet μ)
    {U V A B e R : ℝ} {j : ℕ}

theorem basic (hu : 0 < U) (h : P.signal j 0 ≤ A) : P.average j U ≤ A*U := by
  have hi := (gauss_integrable hu).const_mul A
  have hh := integral_mono (P.signal_int j hu) hi
    (fun r => mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((P.absolute j r).trans h)) (gauss_pos U r).le)
  rw [integral_const_mul,gauss_mass hu] at hh
  exact hh

theorem step [SFinite μ] (hr : 1 ≤ R) (he : 0 < e) (hu : 0 < U) (hv : 0 < V)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : ∀ r, 0 ≤ P.signal j r)
    (h : P.signal j 0 ≤ A)
    (mid : ∀ r, V ≤ |r| → |r| ≤ U*R^e → P.signal j r ≤ B) :
    P.average j U ≤ B*U+A*tax e*R^(-2:ℝ)*(2*U)+exp π*P.average (j+1) V := by
  have h₁ := (gauss_integrable hu).const_mul B
  have hp : 0 < 2*U := by positivity
  have h₂ := (gauss_integrable hp).const_mul (A*tax e*R^(-2:ℝ))
  have h₃ := (P.signal_int j hv).const_mul (exp π)
  have hh := integral_mono (P.signal_int j hu) ((h₁.add h₂).add h₃)
    (fun r => three_parts hr he hu hv ha hb (hz r)
      ((le_abs_self _).trans ((P.absolute j r).trans h)) (mid r))
  simp only [Pi.add_apply] at hh
  have h₄ := integral_add (h₁.add h₂) h₃
  simp only [Pi.add_apply] at h₄
  rw [h₄,integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul,
    gauss_mass hu,gauss_mass hp] at hh
  exact hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (P.delete (Nat.le_succ j) hv) (exp_pos π).le))

end Packet
end Trace

end PlanarPins
