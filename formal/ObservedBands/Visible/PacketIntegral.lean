import ObservedBands.Visible.Expansion

/-! Testing each packet against a modulated measure uses finitely
many translates of its actual Fourier transform. -/

noncomputable section
namespace Visible
open MeasureTheory Real Finset PeakFlat.LowPassSchwartz PeakFlat.ActualFourierLaw
open scoped ComplexConjugate

variable {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype J]

def squareSum (v : J → V) (a : J → ℂ) (x : V) := ‖∑ j, a j*phase (v j) x‖^2

theorem packet_expansion (v : J → V) (a : J → ℂ) (ξ x : V) :
    (squareSum v a x:ℂ)*phase ξ x =
      ∑ i, ∑ j, (a i*conj (a j))*phase (ξ+v i-v j) x := by
  rw [squareSum,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg,phase_add,phase_add,phase_neg,map_mul]
  ring

variable [MeasurableSpace V] [BorelSpace V]
variable (ν : Measure V) [IsFiniteMeasure ν]

theorem integrable_phase (ξ : V) : Integrable (phase ξ) ν :=
  ⟨(phase_measurable ξ).aestronglyMeasurable,
   HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall fun x => (phase_norm ξ x).le)⟩

theorem packet_integral (v : J → V) (a : J → ℂ) (ξ : V) :
    Integrable (fun x => (squareSum v a x:ℂ)*phase ξ x) ν ∧
    (∫ x, (squareSum v a x:ℂ)*phase ξ x ∂ν) =
      ∑ i, ∑ j, (a i*conj (a j))*fourier ν (ξ+v i-v j) := by
  let H (i j : J) (x : V) := (a i*conj (a j))*phase (ξ+v i-v j) x
  have h (i j : J) : Integrable (H i j) ν :=
    (integrable_phase ν _).const_mul _
  have h' (i : J) : Integrable (fun x => ∑ j, H i j x) ν :=
    integrable_finset_sum _ fun j _ => h i j
  simp_rw [packet_expansion]
  constructor
  · exact integrable_finset_sum _ fun i _ => h' i
  · rw [integral_finset_sum _ fun i _ => h' i]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => h i j]
    exact sum_congr rfl fun j _ => by
      unfold H
      rw [fourier_eq_integral]
      exact integral_const_mul _ _

theorem packet_estimate (v : J → V) (a : J → ℂ) (ξ : V) {B : ℝ}
    (ha : ∑ j, ‖a j‖=1) (hb : ∀ i j, ‖fourier ν (ξ+v i-v j)‖≤B) :
    ‖∫ x, (squareSum v a x:ℂ)*phase ξ x ∂ν‖ ≤ B := by
  rw [(packet_integral ν v a ξ).2]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, ‖a i‖*(‖a j‖*B) := by
      refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul,norm_mul,RCLike.norm_conj,←mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb i j) (by positivity)
    _ = _ := by simp_rw [←mul_sum,←sum_mul,ha,one_mul]

end Visible
