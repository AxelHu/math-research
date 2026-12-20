import DependentRotations.WeakScale

/-!
# Quantifiers for the polynomial-accuracy estimate

We may take a single polynomial bound K m^P for the size of the test,
the orbit modulus, and the individual Lipschitz constants. This only
changes the number of repetitions and the exponent requested of the net.
-/

noncomputable section
namespace DependentRotations.Mixing

def radiusPower (A P : ℝ) : ℝ := A + P + 1

def volumeLoss (A P : ℝ) (j : ℕ) : ℝ := radiusPower A P * (j:ℝ) / 2

def netPower (A P : ℝ) (j : ℕ) : ℝ := radiusPower A P + volumeLoss A P j

def coverFactor (C : ℝ) (j : ℕ) : ℝ := Real.sqrt ((2*C+3)^j)

theorem radiusPower_pos {A P : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) :
    0 < radiusPower A P := by
  unfold radiusPower
  positivity

theorem netPower_pos {A P : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (j : ℕ) :
    0 < netPower A P j := by
  have hh := radiusPower_pos hA hP
  unfold netPower volumeLoss
  positivity

theorem enough_repeats (B : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ k : ℕ, 0 < k ∧ B ≤ (k:ℝ) * γ / 4 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (4*B/γ))
  have hk' : (0:ℝ) < k := (le_max_left _ _).trans_lt hk
  have h : 4*B/γ < k := (le_max_right _ _).trans_lt hk
  rw [div_lt_iff₀ hγ] at h
  exact ⟨k, Nat.cast_pos.mp hk', by linarith only [h]⟩

theorem cover_power {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m) (A P : ℝ) (j : ℕ) :
    Real.sqrt (((2*C+3)*m^(radiusPower A P))^j) =
      coverFactor C j * m^(volumeLoss A P j) := by
  rw [mul_pow, Real.sqrt_mul (by positivity : 0 ≤ (2*C+3)^j),
    ← Real.rpow_mul_natCast hm.le, Real.sqrt_eq_rpow (m^(radiusPower A P * (j:ℝ))),
    ← Real.rpow_mul hm.le]
  unfold volumeLoss coverFactor
  rw [show radiusPower A P * (j:ℝ) * (1/2) = radiusPower A P * (j:ℝ) / 2 by ring]

theorem value_powers {K m C A P D X L : ℝ} {j : ℕ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hbig : K * (1 + 3 * coverFactor C j) ≤ m) (hD : netPower A P j ≤ D)
    (hX : X ≤ K * m^P) (hL : L ≤ K * m^P) :
    K * m^P / m^(radiusPower A P) + Real.sqrt (((2*C+3)*m^(radiusPower A P))^j) *
      (m^(-D)*X + 2*m^(-netPower A P j)*L) ≤ m^(-A) := by
  have hm' := zero_lt_one.trans_le hm
  let S := radiusPower A P
  let H := volumeLoss A P j
  let W := coverFactor C j
  have hscale : m^(-D) ≤ m^(-netPower A P j) :=
    Real.rpow_le_rpow_of_exponent_le hm (neg_le_neg hD)
  have h1 : m^(-D)*X ≤ m^(-netPower A P j) * (K*m^P) :=
    (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ m^(-D))).trans
      (mul_le_mul_of_nonneg_right hscale (by positivity))
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 2*m^(-netPower A P j))
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (Real.sqrt_nonneg _)) _).trans ?_
  rw [cover_power hC hm']
  have he : K*m^P/m^S = K*m^(P-S) := by
    rw [Real.rpow_sub hm']
    ring
  have hf : W*m^H * (m^(-netPower A P j)*(K*m^P) +
      2*m^(-netPower A P j)*(K*m^P)) = 3*W*K*m^(P-S) := by
    have hsum : H + -netPower A P j + P = P-S := by
      unfold netPower H S
      ring
    rw [← hsum, Real.rpow_add hm', Real.rpow_add hm']
    ring
  have hg : m^(-A) = m * m^(P-S) := by
    have hsum : -A = 1 + (P-S) := by unfold S radiusPower; ring
    rw [hsum, Real.rpow_add hm', Real.rpow_one]
  rw [he, hf, hg]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hbig
    (Real.rpow_nonneg hm'.le (P-S)))
  unfold W
  ring

end DependentRotations.Mixing
