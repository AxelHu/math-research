import AnalyticOverlaps.LimitComponents

/-! The edge radius M^(-n) 2^(-t), the initial report and the
uniform diameter condition for a row of k slots. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Real Filter
open scoped Classical Topology

def tiny (x : ℝ) := (2 : ℝ)^(-x)

def edgeRadius (M n : ℕ) (x : ℝ) := tiny x / (M : ℝ)^n

variable {M a n t k : ℕ} {x y : ℝ}

lemma tiny_pos (x : ℝ) : 0 < tiny x := by unfold tiny; positivity

lemma tiny_anti : Antitone tiny := by
  intro x y h
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)

lemma tiny_add (x y : ℝ) : tiny (x+y) = tiny x * tiny y := by
  rw [tiny, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rfl

lemma tiny_nat (t : ℕ) : tiny t = ((2 : ℝ)^t)⁻¹ := by
  rw [tiny, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

lemma tiny_tendsto : Tendsto (fun t : ℕ => tiny t) atTop (𝓝 0) := by
  simp_rw [tiny_nat]
  exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2))

lemma edgeRadius_nonneg (M n : ℕ) (x : ℝ) : 0 ≤ edgeRadius M n x :=
  div_nonneg (tiny_pos x).le (by positivity)

lemma edgeRadius_anti (M n : ℕ) : Antitone (edgeRadius M n) := by
  intro x y h
  exact div_le_div_of_nonneg_right (tiny_anti h) (by positivity)

lemma charge_bits {m : ℕ} (h : (m : ℝ) + x ≤ y) :
    (2 : ℝ)^m * tiny y ≤ tiny x := by
  refine (mul_le_mul_of_nonneg_left (tiny_anti h) (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq ?_
  rw [tiny_add, tiny_nat, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma edge_of_slack (hM : 0 < M) (h : (M : ℝ)*n+x ≤ y) :
    tiny y ≤ edgeRadius M n x := by
  rw [edgeRadius, le_div_iff₀ (by positivity), mul_comm]
  have hm : (M : ℝ)^n ≤ (2 : ℝ)^(M*n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_two_pow_self.le) _
  exact (mul_le_mul_of_nonneg_right hm (tiny_pos y).le).trans
    (charge_bits (by simpa only [Nat.cast_mul] using h))

lemma initial_radius (hM : 0 < M) (ha : 1 ≤ a) (hn : M ≤ n) :
    tiny (scale (a+1) n 0) ≤ edgeRadius M n (scale a n 0) := by
  apply edge_of_slack hM
  have h : M+1 ≤ 2^n := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) hn)
  have eq : scale (a+1) n 0 = 2^n * scale a n 0 := by
    simp only [scale, budget, width, pow_zero, mul_one, Nat.succ_mul, pow_add]
    exact Nat.mul_comm _ _
  have aux : M*n + scale a n 0 ≤ scale (a+1) n 0 := by
    calc
      _ ≤ M * scale a n 0 + scale a n 0 := Nat.add_le_add_right
        (Nat.mul_le_mul_left M (scale_ge ha n 0)) _
      _ = (M+1)*scale a n 0 := by ring
      _ ≤ 2^n*scale a n 0 := Nat.mul_le_mul_right _ h
      _ = _ := eq.symm
  exact_mod_cast aux

lemma twice_le_pow (n : ℕ) : 2*n ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      rw [pow_succ]
      omega

lemma row_diameter (h : 2*k ≤ t) :
    (k : ℝ)*tiny t ≤ tiny ((t : ℝ)/2) := by
  have hk : (k : ℝ) ≤ (2 : ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self.le
  have ht : 2 * (k : ℝ) ≤ t := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right hk (tiny_pos _).le).trans
    (charge_bits (by linarith))

end AnalyticOverlaps.Limit
