import FourierEnvelopes.Quartic
import SemigroupLimits.CircleAverage
import Mathlib.Tactic.FieldSimp

/-!
# Mean square of complex tests on an increment grid

The observables can be squared increments, or squared absolute increments
minus their Gaussian mean. A uniform error for each pair is allowed.
-/

namespace FourierEnvelopes

noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate

variable {I H Ω : Type*} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω}

def correlation (μ : Measure Ω) (Y : I → Ω → ℂ) (i j : I) : ℂ :=
  ∫ x, Y i x * conj (Y j x) ∂μ

variable {Y : I → Ω → ℂ} {c : I → ℂ}

theorem quadratic_identity (c : I → ℂ)
    (hY : ∀ i j, Integrable (fun x => Y i x * conj (Y j x)) μ) :
    ((∫ x, ‖∑ i, c i * Y i x‖^2 ∂μ : ℝ) : ℂ) =
      ∑ i, ∑ j, (c i * conj (c j)) * correlation μ Y i j := by
  let T (i j : I) (x : Ω) := (c i * conj (c j)) * (Y i x * conj (Y j x))
  have hT (i j : I) : Integrable (T i j) μ :=
    (hY i j).const_mul _
  have he (x : Ω) : ((‖∑ i, c i * Y i x‖^2 : ℝ) : ℂ) = ∑ i, ∑ j, T i j x := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    unfold T
    ring
  rw [← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hT i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => hT i j)]
  refine sum_congr rfl fun j _ => ?_
  exact integral_const_mul _ _

theorem quadratic_bound (hc : ∀ i, ‖c i‖ ≤ 1)
    (hY : ∀ i j, Integrable (fun x => Y i x * conj (Y j x)) μ) :
    ∫ x, ‖∑ i, c i * Y i x‖^2 ∂μ ≤ ∑ i, ∑ j, ‖correlation μ Y i j‖ := by
  have hpos : 0 ≤ ∫ x, ‖∑ i, c i * Y i x‖^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [← Complex.norm_of_nonneg hpos, quadratic_identity c hY]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (mul_le_one₀ (hc i) (norm_nonneg _) (hc j))

variable [Fintype H] [DecidableEq I] [Nonempty I]
variable {W : H → H → ℝ} {A D : I → H → ℝ} {C R L η : ℝ}

theorem Allocation.grid (p : Allocation W A D R) (hC : 0 ≤ C)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hY : ∀ i j, Integrable (fun x => Y i x * conj (Y j x)) μ)
    (hK : ∀ i j, ‖correlation μ Y i j‖ ≤ (if i = j then L else 0) +
      C * overlap (profile W A D) i j + η) :
    ∫ x, ‖(∑ i, c i * Y i x) / (Fintype.card I : ℂ)‖^2 ∂μ ≤
      (L + C*R^4) / Fintype.card I + η := by
  have hn : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [norm_div, Complex.norm_natCast, div_pow]
  rw [integral_div]
  apply le_trans (div_le_div_of_nonneg_right
    ((quadratic_bound hc hY).trans (p.kernel_bound hC hK)) (sq_nonneg _))
  exact le_of_eq (by field_simp)

end
end FourierEnvelopes
