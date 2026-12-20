import HolomorphicOverlaps.PlaneInteger

/-!
# Exact conversion of real precisions to integer bits
-/

noncomputable section
namespace HolomorphicOverlaps.History

def bits (W : ℕ) (D : ℝ) : ℕ := ⌊D/W⌋₊

variable {W p d C : ℕ} {D H B : ℝ}

lemma bits_lower (hW : 0 < W) (hD : (C : ℝ)*W ≤ D) : C ≤ bits W D :=
  Nat.le_floor ((le_div_iff₀ (by positivity : 0 < (W : ℝ))).mpr hD)

lemma bits_upper (hW : 0 < W) (hD : 0 ≤ D) : (W : ℝ)*bits W D ≤ D := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < (W : ℝ))).mp
    (Nat.floor_le (show 0 ≤ D / (W : ℝ) by positivity))

lemma bits_advance (hW : 0 < W) (hD : 0 ≤ D) (hB : (p : ℝ) ≤ B) (he : H = B^d*D) :
    p^d * bits W D ≤ bits W H := by
  apply bits_lower hW
  rw [he, Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_comm ((bits W D : ℕ) : ℝ)]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hB d) (bits_upper hW hD)
    (by positivity) (pow_nonneg ((Nat.cast_nonneg _).trans hB) d)

lemma bits_read (hk : 0 < bits W D) :
    (1/2 : ℝ)^(bits W D) ≤ 2^(-(1/(2*(W : ℝ))*D)) := by
  have h : (1/(2*(W : ℝ)))*D ≤ (bits W D : ℝ) := by
    have hl : D / W < (bits W D : ℝ) + 1 := Nat.lt_floor_add_one _
    have hu : (1 : ℝ) ≤ (bits W D : ℝ) := by exact_mod_cast (show 1 ≤ bits W D from hk)
    rw [show (1/(2*(W : ℝ)))*D = D/W/2 by ring]
    linarith
  rw [Real.rpow_neg_eq_inv_rpow, one_div, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h

lemma bits_terminal (hW : 0 < W) (hD : 0 ≤ D) :
    (2:ℝ)^(-(2*D)) ≤ (1/2 : ℝ)^(2*(W*bits W D)) := by
  rw [Real.rpow_neg_eq_inv_rpow, one_div, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
  push_cast
  exact mul_le_mul_of_nonneg_left (bits_upper hW hD) (by norm_num)

end HolomorphicOverlaps.History
