import CircleLists.Ordered.LorentzFubini

/-! Hilbert–Schmidt bounds from pointwise spectral data, with almost-everywhere tests. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ) (A : H →L[ℂ] Lp E 2 ν)

def Spectrum (b : ℝ → ℝ) : Prop :=
  Integrable b ν ∧ ∀ (n : ℕ) (v : Fin n → H), Orthonormal ℂ v →
    ∀ᵐ u ∂ν, ∑ j, ‖A (v j) u‖^2 ≤ b u

variable {b : ℝ → ℝ}

theorem from_operator (S : ℝ → H →L[ℂ] E) (hi : Integrable b ν)
    (hS : ∀ᵐ u ∂ν, Hilbert.HS (S u) (b u))
    (hr : ∀ x, ∀ᵐ u ∂ν, A x u = S u x) : Spectrum ν A b := by
  refine ⟨hi,fun n v hv => ?_⟩
  have hg : ∀ᵐ u ∂ν, ∀ j, A (v j) u = S u (v j) := ae_all_iff.mpr (fun j => hr _)
  filter_upwards [hS,hg] with u hs he
  simp_rw [he]
  exact hs n v hv

theorem row_hs (a t : ℝ) (hb : Spectrum ν A b) :
    Hilbert.HS (row ν A a t) (allowance ν b (a*t)) := by
  intro n v hv
  have hu (j : Fin n) := lorentz_integrable ν (sq_mem ν (A (v j))) (a*t)
  simp_rw [row_norm]
  rw [←integral_finset_sum _ (fun j _ => hu j)]
  apply integral_mono_ae (integrable_finset_sum _ (fun j _ => hu j)) (lorentz_integrable ν hb.1 _)
  filter_upwards [hb.2 n v hv] with u ht
  rw [←Finset.mul_sum,←weight_sq]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

end Radial

end CircleLists.Ordered
