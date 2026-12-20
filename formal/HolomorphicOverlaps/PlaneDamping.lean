import HolomorphicOverlaps.PlaneTrail

/-!
# A graph-independent choice of interpolation order and error scale
-/

noncomputable section
namespace HolomorphicOverlaps

variable {c s d e τ η A : ℝ} {n k : ℕ}

def sampleGain (d s : ℝ) := 1 + 2 / s * d

def cutoff (c : ℝ) (n : ℕ) := c^(n+1) / 2

def amplitude (A d e : ℝ) (n : ℕ) := 2 + n * A^n * 2 + ((2/e)*d)^n

lemma sampleGain_one (hd : 0 ≤ d) (hs : 0 < s) : 1 ≤ sampleGain d s := by
  unfold sampleGain
  exact le_add_of_nonneg_right (by positivity)

lemma sampleGain_upper (hd : 0 ≤ d) (hs : 0 < s) (hc : 0 < c) (k : ℕ) :
    2 / (c^k * s) * ((1/4)^k * d) ≤ sampleGain d s / c^k := by
  have hu : (1/4 : ℝ)^k * d ≤ d :=
    mul_le_of_le_one_left hd (pow_le_one₀ (by norm_num) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 / (c^k * s))).trans ?_
  calc
    _ = (2 / s * d) / c^k := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_pos hc k).le

lemma cutoff_bound (ht : τ ≤ cutoff c n ^ k) :
    τ ≤ (c^k)^n * (c^k * (1/2)^k) := by
  calc
    _ ≤ cutoff c n ^ k := ht
    _ = _ := by
      unfold cutoff
      rw [div_pow, pow_succ, mul_pow, ← pow_mul, Nat.mul_comm n k, pow_mul, div_pow, one_pow]
      ring

lemma decay_data (hc : 0 < c) (ha : 0 ≤ A) (ht : τ ≤ cutoff c n ^ k) :
    (n : ℝ) * (A / c^k)^n * (2*τ) ≤ n * A^n * 2 * (c^k * (1/2)^k) := by
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cutoff_bound ht) (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (n : ℝ) * (A / c^k)^n)).trans ?_
  rw [div_pow]
  field_simp
  exact le_rfl

lemma decay_remainder (hd : 0 ≤ d) (he : 0 < e) (hη : η ≤ 1)
    (hn : (1/4 : ℝ)^n ≤ c/2) (k : ℕ) :
    ((2/e)*((1/4)^k*d))^n * η ≤ ((2/e)*d)^n * (c^k * (1/2)^k) := by
  refine (mul_le_of_le_one_right (by positivity) hη).trans ?_
  rw [mul_comm ((1/4 : ℝ)^k), ← mul_assoc, mul_pow, ← pow_mul,
    Nat.mul_comm k n, pow_mul, ← mul_pow, mul_one_div]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn k) (by positivity)

end HolomorphicOverlaps
