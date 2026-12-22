import EntropySlopes.Gaussian.DifferenceChannel
import EntropySlopes.Gaussian.CurveCost

/-!
# Rounding the two Gaussian observations to the dyadic lattice

This comparison holds at every nonnegative integer time, including
times finer than the original lattice. No loss depends on the level.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

open EntropyIncrements.Gauss Lattice Uniform

namespace Line

private theorem floor_error (x y : ℝ) :
    abs (|(⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)| - |x-y|) ≤ 1 := by
  have h : |((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)) - (y-x)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [Int.floor_le x, Int.lt_floor_add_one x,
      Int.floor_le y,Int.lt_floor_add_one y]
  rw [abs_sub_comm x y]
  apply abs_le.mpr
  constructor
  · rw [abs_sub_comm] at h
    linarith only [(abs_sub_abs_le_abs_sub (y-x) ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ))).trans h]
  · exact (abs_sub_abs_le_abs_sub _ _).trans h

def cell (n m : ℕ) (z : Points) := dyad (signal n) m z 0

theorem scale_eq (m : ℕ) : exp (binaryTime m) = 2 ^ m := by
  rw [binaryTime,mul_comm,Real.exp_nat_mul,exp_log (by norm_num)]

theorem resolution (n m : ℕ) (D : Finset Points) (j : Bool) :
    Resolves (oneSlot n D j) (observe D j (cell n m)) (binaryTime m) := by
  intro a b
  rw [oneSlot_eq,scale_eq]
  have h := floor_error (2^m * coord n (a j)) (2^m * coord n (b j))
  change abs (|(cell n m (b j) : ℝ) - cell n m (a j)| -
    |2^m * signed n j (a j) - 2^m * signed n j (b j)|) ≤ 1
  cases j
  · simp only [signed,Bool.false_eq_true,if_false,mul_neg,neg_sub_neg,abs_sub_comm
      (2^m * coord n (b false))]
    exact h
  · exact h

variable (n : ℕ) {D : Finset Points} (hD : D.Nonempty)

include hD in
theorem label (m : ℕ) (j : Bool) :
    Lattice.cost (law D) (observe D j (cell n m)) =
      labelEntropy D (dyad (signal n) m) * log 2 := by
  rw [← marginal_cost hD j]
  have hh := relabel (law D) (observe D j (dyad (signal n) m))
    (fun z : Points => z 0) zeroth_injective
  exact hh

theorem oneSlot_error (m : ℕ) (j : Bool) :
    |labelEntropy D (dyad (signal n) m) * log 2 -
      ((data n hD).part j).F (binaryTime m)| ≤ 6 := by
  rw [← label n hD m j]
  exact curve_close (law_pos hD) (law_sum hD) (resolution n m D j)

theorem log_two_half : 1/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem sampling_error (m : ℕ) :
    |labelEntropy D (dyad (signal n) m) - (Pair.curve (data n hD)).entropy m| ≤ 12 := by
  have h₁ := abs_le.mp (oneSlot_error n hD m true)
  have h₂ := abs_le.mp (oneSlot_error n hD m false)
  change |labelEntropy D (dyad (signal n) m) - Pair.bits (data n hD) m| ≤ _
  unfold Pair.bits
  rw [abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ Pair.log2_pos]
    linarith only [h₁.1,h₂.1,log_two_half]
  · rw [sub_le_comm,le_div_iff₀ Pair.log2_pos]
    linarith only [h₁.2,h₂.2,log_two_half]

end Line
end EntropySlopes.Gaussian
