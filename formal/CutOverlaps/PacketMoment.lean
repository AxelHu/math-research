import CutOverlaps.PacketTariff

/-! An integer observation costs at most its logarithmic width plus
an absolute constant. Only a bound on the second moment is needed. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory
variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F] [Fintype F]
variable (P : Measure F) [IsProbabilityMeasure P] (f : F → ℝ)

theorem first_bound {s : ℝ} (hs : 0 ≤ s) (h : ∫ x, (f x)^2 ∂P ≤ s^2) :
    ∫ x, |f x| ∂P ≤ s := by
  set a := ∫ x, |f x| ∂P
  have hh : 0 ≤ ∫ x, ((f x)^2 - 2*a*|f x| + a^2) ∂P := by
    refine integral_nonneg fun x => ?_
    rw [Pi.zero_apply]
    nlinarith [sq_nonneg (|f x|-a),sq_abs (f x)]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  apply (sq_le_sq₀ (integral_nonneg fun x => abs_nonneg (f x)) hs).mp
  change a^2 ≤ s^2
  change 0 ≤ (∫ x, (f x)^2 ∂P)-2*a*a+a^2 at hh
  nlinarith

theorem round_abs (x : ℝ) : |(⌊x⌋:ℝ)| ≤ |x| + 1 := by
  rw [abs_le]
  constructor <;>
    linarith [Int.floor_le x,Int.lt_floor_add_one x,le_abs_self x,neg_le_abs x]

theorem integer_price (g : F → ℤ) {B : ℝ} (hB : 1 ≤ B)
    (h : ∫ x, |(g x:ℝ)| ∂P ≤ B) :
    price P g ≤ Real.log B / Real.log 2 + (2 + 1 / Real.log 2) := by
  have hp : 0 < B := by linarith
  apply (subcode P g (lengthCode B) (length_positive hp) (length_sum hB _)).trans
  simp_rw [length_bits hp]
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_div,integral_div,add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl
    (div_le_div_of_nonneg_right ((div_le_one hp).mpr h) log_two_pos.le))

theorem scalar_price {s : ℝ} (hs : 0 ≤ s) (h : ∫ x, (f x)^2 ∂P ≤ s^2) (M : ℕ) :
    price P (fun x => ⌊(M:ℝ)*f x⌋) ≤ span M s + (2 + 1 / Real.log 2) := by
  apply integer_price P _ (B := 1 + M*s) (le_add_of_nonneg_right (by positivity))
  have hp (x : F) : |(⌊(M:ℝ)*f x⌋:ℝ)| ≤ (M:ℝ)*|f x| + 1 := by
    simpa only [abs_mul,Nat.abs_cast] using round_abs ((M:ℝ)*f x)
  apply (integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hp).trans
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_const,probReal_univ,one_smul,add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (first_bound P f hs h)
    (Nat.cast_nonneg M))

end CutOverlaps.Dictionary.Packet
