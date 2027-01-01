import PNNoise

/-! # Nearest integers and a transfer bound on adjacent factors -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

namespace Noise

def center (z : ℝ) : ℤ := ⌊z + 1/2⌋

theorem center_le (z : ℝ) : |z-(center z:ℝ)| ≤ 1/2 := by
  unfold center
  have lo := Int.floor_le (z+1/2)
  have hi := Int.lt_floor_add_one (z+1/2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem center_root {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    center z = 0 ∨ center z = 1 := by
  have h := abs_le.mp (center_le z)
  have l : -1 < center z := by
    have u : (-1:ℝ) < center z := by linarith
    exact_mod_cast u
  have r : center z < 2 := by
    have u : (center z:ℝ) < 2 := by linarith
    exact_mod_cast u
  omega

theorem rem_bound (b : ℕ) (z : ℝ) : |center (b*z)-(b:ℤ)*center z| ≤ (b:ℤ)+1 := by
  have hi := abs_le.mp (center_le (b*z))
  have lo := abs_le.mp (center_le z)
  have t := Nat.cast_nonneg (α := ℝ) b
  have h : |(center (b*z):ℝ)-b*(center z:ℝ)| ≤ (b:ℝ)+1 := by
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left lo.1 t, mul_le_mul_of_nonneg_left lo.2 t]
  exact_mod_cast h

variable {b : ℕ} (D : Noise b)

theorem center_good (hb : 1 < b) {z : ℝ} (h : D.q < D.phi z) :
    |z-center z| < D.δ := by
  obtain ⟨k,hk⟩ := D.loss z h
  have hd : D.δ ≤ 1/2 := by
    have hb' : (1:ℝ) < b := by exact_mod_cast hb
    nlinarith [D.small]
  have hz : center z = k := by
    apply sub_eq_zero.mp
    apply gap_int
    push_cast
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp (center_le z),abs_lt.mp hk]
  rwa [hz]

theorem next_center (hb : 1 < b) (z : ℝ) (hz : D.q < D.phi z)
    (hw : D.q < D.phi (b*z)) : center (b*z) = b*center z := by
  have hi := abs_lt.mp (D.center_good hb hw)
  have lo := abs_lt.mp (D.center_good hb hz)
  have t := Nat.cast_nonneg (α := ℝ) b
  apply sub_eq_zero.mp
  apply gap_int
  push_cast
  rw [abs_lt]
  constructor <;> linarith [D.small, mul_le_mul_of_nonneg_left lo.1.le t,
    mul_le_mul_of_nonneg_left lo.2.le t]

def weight (p : ℕ) (d : ℤ) : ℝ := if d = 0 then 1 else D.q^p

theorem weight_nn (p : ℕ) (d : ℤ) : 0 ≤ D.weight p d := by
  unfold weight
  split
  · exact zero_le_one
  · exact pow_nonneg D.q0 p

theorem paired (hb : 1 < b) (p : ℕ) (z : ℝ) :
    (D.phi z * D.phi (b*z))^p ≤
      D.weight p (center (b*z)-(b:ℤ)*center z) := by
  have first := mul_le_of_le_one_right (D.nonneg z) (D.unit (b*z))
  have last := mul_le_of_le_one_left (D.nonneg (b*z)) (D.unit z)
  have h : 0 ≤ D.phi z * D.phi (b*z) := mul_nonneg (D.nonneg _) (D.nonneg _)
  unfold weight
  split
  · exact pow_le_one₀ h (first.trans (D.unit _))
  · rename_i ne
    apply pow_le_pow_left₀ h
    by_contra! high
    exact ne (sub_eq_zero.mpr (D.next_center hb z (high.trans_le first) (high.trans_le last)))

end Noise

end Normality
