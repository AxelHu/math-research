import PNLocalPhase

/-! # Condition on the original tail before drawing the new one -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace LocalPhase
variable {b k : ℕ} {a : ℝ} (G : LocalPhase b k)

theorem affine_mean (μ : Measure ℝ) (z x : ℝ) :
    (∫ y, G.tangent z x y ∂μ) =
      G.factor z x * fourier μ (G.level (z+x)) :=
  integral_const_mul (G.factor z x) (fun y => wave (G.level (z+x)*y))

theorem exchange (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : ∀ᵐ y ∂μ, y ∈ Set.Icc (0:ℝ) 1) (z : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖∫ y, G.signal (z+y) ∂μ‖ ≤
      ‖G.A (z+x)‖ * ‖fourier μ (G.level (z+x))‖ + G.error := by
  have hi' := G.shifted_int μ z
  have hv := G.tangent_int μ z x
  have e : ‖(∫ y, G.signal (z+y) ∂μ) - ∫ y, G.tangent z x y ∂μ‖ ≤ G.error := by
    rw [← integral_sub hi' hv]
    refine (norm_integral_le_of_norm_le_const
      (hi.mono (fun y hy => G.tangent_error z hx hy))).trans ?_
    simp
  have bound : ‖∫ y, G.tangent z x y ∂μ‖ =
      ‖G.A (z+x)‖ * ‖fourier μ (G.level (z+x))‖ := by
    rw [G.affine_mean,norm_mul,G.factor_norm]
  rw [← bound,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add e le_rfl)

def response (D : Noise b) (x : ℝ) : ℝ :=
  ‖G.A x‖ * D.test k (G.slope x)

theorem response_cont (D : Noise b) : Continuous (G.response D) :=
  G.Ac.norm.mul ((D.test_continuous k).comp G.sc)

theorem response_le (D : Noise b) (x : ℝ) : ‖G.response D x‖ ≤ 1 := by
  have nn := mul_nonneg (norm_nonneg (G.A x)) (D.test_nonneg k (G.slope x))
  rw [response,Real.norm_eq_abs,abs_of_nonneg nn]
  exact mul_le_one₀ (G.unit x) (D.test_nonneg _ _) (D.test_le _ _)

theorem resample (hb : 1 < b) (ha : 0 < a) (P : Digits b a)
    (hi : ∀ᵐ y ∂(P.tail 0), y ∈ Set.Icc (0:ℝ) 1)
    (D : Noise b) (eq : D.phi = major a) (z : ℝ) :
    ‖∫ y, G.signal (z+y) ∂(P.tail 0)‖ ≤
      (∫ x, G.response D (z+x) ∂(P.tail 0)) + G.error := by
  letI := P.prob 0
  have h (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      ‖∫ y, G.signal (z+y) ∂(P.tail 0)‖ ≤ G.response D (z+x) + G.error :=
    (G.exchange _ hi z hx).trans (add_le_add
      (mul_le_mul_of_nonneg_left (scaled_cf P hb ha D eq k (G.slope (z+x))) (norm_nonneg _))
      le_rfl)
  have h1 : Integrable (fun x => G.response D (z+x)) (P.tail 0) :=
    (integrable_const (1:ℝ)).mono'
      ((G.response_cont D).comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => G.response_le D _))
  have h2 : Integrable (fun x => G.response D (z+x) + G.error) (P.tail 0) :=
    h1.add (integrable_const _)
  have e := integral_mono_ae (integrable_const _) h2 (hi.mono h)
  simpa [integral_add h1 (integrable_const G.error)] using e

end LocalPhase

end Normality
