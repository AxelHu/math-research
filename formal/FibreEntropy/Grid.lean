import FibreEntropy.Separation

/-!
# Aligned finite grids

The quotient digit and the observed finite tail reconstruct the finer grid
label exactly. Half-open cells and endpoints are included throughout.
-/

open TwoStrips

namespace FibreEntropy
noncomputable section

variable {P a d M N : ℕ} {x y θ : ℝ} {B : Sites}

def digit (d : ℕ) (x : ℝ) : ℤ := ⌊(d : ℝ)*Int.fract x⌋

theorem digit_bounds (hd : 0 < d) (x : ℝ) : 0 ≤ digit d x ∧ digit d x < d := by
  unfold digit
  rw [Int.le_floor, Int.floor_lt, Int.cast_zero, Int.cast_natCast]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _),
    mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)⟩

theorem digit_decomposition (d : ℕ) (x : ℝ) :
    (d : ℝ)*Int.fract x = (digit d x : ℝ) + Int.fract ((d : ℝ)*x) := by
  have he : Int.fract ((d : ℝ)*Int.fract x) = Int.fract ((d : ℝ)*x) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨-((d : ℤ)*⌊x⌋), ?_⟩
    unfold Int.fract
    push_cast
    ring
  rw [← he, digit]
  unfold Int.fract
  ring

theorem digit_product (d M : ℕ) (x : ℝ) :
    digit (d*M) x = M * digit d x + digit M ((d : ℝ)*x) := by
  have he : ((d*M : ℕ) : ℝ)*Int.fract x =
      (((M : ℤ)*digit d x : ℤ) : ℝ) + M*Int.fract ((d : ℝ)*x) := by
    push_cast
    rw [mul_comm (d : ℝ), mul_assoc, digit_decomposition d, mul_add]
  rw [digit, he, Int.floor_intCast_add]
  rfl

theorem digit_error (h : digit M x = digit M y) :
    (M : ℝ) * |Int.fract x - Int.fract y| < 1 := by
  rw [← Nat.abs_cast (R := ℝ) M, ← abs_mul, mul_sub,
    digit_decomposition, digit_decomposition, h, add_sub_add_left_eq_sub, abs_lt]
  constructor <;> linarith [Int.fract_nonneg ((M : ℝ)*x), Int.fract_lt_one ((M : ℝ)*x),
    Int.fract_nonneg ((M : ℝ)*y), Int.fract_lt_one ((M : ℝ)*y)]

theorem digit_equal (hd : 0 < d)
    (ht : (d : ℝ)*θ = Int.fract ((d : ℝ)*x) - Int.fract ((d : ℝ)*y))
    (hz : IntegralReal (x-y-θ)) : digit d x = digit d y := by
  obtain ⟨n,hn⟩ := hz
  have hm : (digit d x - digit d y : ℤ) = (d : ℤ)*(n - ⌊x⌋ + ⌊y⌋) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← hn]
    have hx := digit_decomposition d x
    have hy := digit_decomposition d y
    unfold Int.fract at hx hy ht
    linarith
  obtain ⟨hx₀,hx⟩ := digit_bounds hd x
  obtain ⟨hy₀,hy⟩ := digit_bounds hd y
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_,hm⟩ (by omega))

theorem Separates.finite (h : Separates P a d B) (hd : 0 < d)
    (hN : ∀ q ∈ B, q.1+q.2 ≤ N)
    (hM : (a*P+1)^N ≤ d*M)
    (ht : digit M ((d : ℝ)*x) = digit M ((d : ℝ)*y))
    (he : ∀ q ∈ B, carry P a x q = carry P a y q) :
    digit d x = digit d y ∧ digit (d*M) x = digit (d*M) y := by
  let θ := (Int.fract ((d : ℝ)*x) - Int.fract ((d : ℝ)*y)) / d
  have heq : (d : ℝ)*θ = Int.fract ((d : ℝ)*x) - Int.fract ((d : ℝ)*y) :=
    mul_div_cancel₀ _ (by positivity)
  have hab : ((a*P+1 : ℕ) : ℝ)^N * |θ| ≤ 1 := by
    have hM' : ((a*P+1 : ℕ) : ℝ)^N ≤ (M : ℝ)*d := by rw [mul_comm (M : ℝ)]; exact_mod_cast hM
    refine (mul_le_mul_of_nonneg_right hM' (abs_nonneg _)).trans ?_
    have he' := congrArg abs heq
    rw [abs_mul, Nat.abs_cast] at he'
    rw [mul_assoc, he']
    exact (digit_error ht).le
  have hz : IntegralReal ((d : ℝ)*(x-y-θ)) := by
    refine ⟨⌊(d : ℝ)*x⌋ - ⌊(d : ℝ)*y⌋, ?_⟩
    rw [mul_sub, heq, Int.fract, Int.fract, Int.cast_sub]
    ring
  have hdig := digit_equal hd heq (h x y θ N hN hab hz he)
  exact ⟨hdig, by rw [digit_product, digit_product, hdig, ht]⟩

end
end FibreEntropy
