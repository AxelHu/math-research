import CutOverlaps.CutWeights

/-! A direct factorisation of the expectation of any
two scalar tests under a product restriction. -/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps.Dictionary.Narrow

variable {Ω : Type*} [MeasurableSpace Ω]

def apart (μ : Measure Ω) (C : Set Ω) (U V : Ω → ℝ) :=
  ∀ f g : ℝ → ℝ, μ.real C * (∫ x in C, f (U x)*g (V x) ∂μ) =
    (∫ x in C, f (U x) ∂μ) * (∫ x in C, g (V x) ∂μ)

theorem double [MeasurableSingletonClass Ω] [Fintype Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (C : Set Ω) (f g : Ω → ℝ) :
    (∫ x in C, f x ∂μ)*(∫ x in C, g x ∂μ) =
      ∑ z : Ω × Ω, weight μ C z.1 * weight μ C z.2 * (f z.1 * g z.2) := by
  rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite,
    Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [weight,smul_eq_mul]
  ring

variable {E : Type*} {m : ℕ} (p : Fin m → Law E)

theorem factor {C : Set (Samples p)} (ok : rectangle p C)
    (i : Fin m) (U V : Samples p → ℝ)
    (moves : ∀ x y, U (replace p i x y) = U y)
    (fixed : ∀ x y, V (replace p i x y) = V x) :
    apart (copies p) C U V := by
  intro f g
  have one : (copies p).real C = ∫ _ in C, (1:ℝ) ∂copies p := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [one,double,double]
  refine Fintype.sum_equiv (exchange p i) _ _ ?_
  rintro ⟨x,y⟩
  change _ = weight _ _ (replace p i x y) * weight _ _ (replace p i y x) *
    (f (U (replace p i x y)) * g (V (replace p i y x)))
  rw [internal p ok,moves,fixed,one_mul]

end CutOverlaps.Dictionary.Narrow
