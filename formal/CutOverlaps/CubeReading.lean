import CutOverlaps.CubeUpper

/-! Uniform atom bound for the actual floor reading. The comparison
is translation invariant, so the centre need not lie on the grid. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory
variable {K E : Type*} [Fintype K] {m M : ℕ} {p : Fin m → Law E}
variable {V : Terms p K} {σ : K → ℝ}

def mesh (M : ℕ) (y : K → ℝ) (j : K) := ⌊(M:ℝ)*y j⌋

omit [Fintype K] in
theorem narrow {y z : K → ℝ} (h : mesh M y = mesh M z) (j : K) :
    |(M:ℝ)*(y-z) j| ≤ 1 := by
  have e : ⌊(M:ℝ)*y j⌋ = ⌊(M:ℝ)*z j⌋ := congrFun h j
  have h₁ := Int.floor_le ((M:ℝ)*y j)
  have h₂ := Int.lt_floor_add_one ((M:ℝ)*y j)
  rw [e] at h₁ h₂
  rw [Pi.sub_apply,mul_sub,abs_le]
  constructor <;> linarith [Int.floor_le ((M:ℝ)*z j),Int.lt_floor_add_one ((M:ℝ)*z j)]

def cubeMass (V : Terms p K) (M : ℕ) (z : K → ℝ) :=
  (Narrow.copies p).real {x | mesh M (packetSum V x) = mesh M z}

theorem lower_kernel (V : Terms p K) (M : ℕ) (z : K → ℝ) :
    cubeMass V M z * ((M:ℝ)^2/4)^Fintype.card K ≤
      ∑ x, atoms p x * kernel M (packetSum V x-z) := by
  let S := {x | mesh M (packetSum V x) = mesh M z}
  have h : cubeMass V M z = ∑ x, atoms p x * S.indicator (fun _ => (1:ℝ)) x := by
    rw [cubeMass,←integral_indicator_one (Set.to_countable S).measurableSet,
      integral_fintype Integrable.of_finite]
    exact sum_congr rfl fun x _ => smul_eq_mul _ _
  rw [h,sum_mul]
  refine sum_le_sum fun x _ => ?_
  have hx : 0 ≤ atoms p x := measureReal_nonneg
  by_cases e : x ∈ S
  · rw [Set.indicator_of_mem e,mul_one]
    exact mul_le_mul_of_nonneg_left (thick (narrow e)) hx
  rw [Set.indicator_of_notMem e,mul_zero,zero_mul]
  exact mul_nonneg hx (sq_nonneg _)

theorem mass_bound (hM : 0 < M)
    (hc : centred V) (hs : small V M) (hd : diagonal V σ)
    (hσ : ∀ j, 0 ≤ σ j) (h₂ : ∀ j, σ j ≤ 2) (z : K → ℝ) :
    cubeMass V M z * bins M σ ≤ (44:ℝ)^Fintype.card K := by
  have hp : 0 ≤ bins M σ :=
    prod_nonneg fun j _ => by have := hσ j; positivity
  apply le_of_mul_le_mul_right _ (show 0 < ((M:ℝ)^2/4)^Fintype.card K by positivity)
  rw [mul_right_comm,←mul_pow,show (44:ℝ)*((M:ℝ)^2/4) = 11*(M:ℝ)^2 by ring]
  exact (mul_le_mul_of_nonneg_right (lower_kernel V M z) hp).trans
    (upper hc hs hd hσ h₂ z)

end CutOverlaps.Dictionary.Packet
