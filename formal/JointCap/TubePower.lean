import JointCap.SmallBlocks
import JointCap.ReverseHolder

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {q : ℝ}

/-- Unlike a partition, an auxiliary-law estimate includes every hit,
including any hit whose original mass is zero. At order zero its mass
factor is one, exactly as in the tube statement. -/
theorem hit_power {I : Type*} {s : Finset I} {p c x : I → ℝ} {m : ℝ}
    (h₀ : 0 ≤ q) (hq : q < 1)
    (hp : ∀ i ∈ s, 0 < p i) (hc : ∀ i ∈ s, 0 < c i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hh : ∑ i ∈ s, p i * x i ≤ m) (hs : ∑ i ∈ s, c i ≤ 1) :
    ∑ i ∈ s, p i * exp ((q - 1) * log (p i / c i)) * (x i) ^ q ≤ m ^ q := by
  rcases h₀.eq_or_lt with h | h
  · rw [← h, Real.rpow_zero]
    apply le_trans _ hs
    apply Finset.sum_le_sum
    intro i hi
    rw [Real.rpow_zero, mul_one, zero_sub, neg_one_mul, exp_neg,
      Real.exp_log (div_pos (hp i hi) (hc i hi)), inv_div, mul_div_cancel₀ _ (hp i hi).ne']
  have he (z : ℝ) : positivePower q z = z ^ q := by
    unfold positivePower
    split_ifs with hz
    · rw [hz, Real.zero_rpow h.ne']
    · rfl
  have hz := charge_holder_reverse h₀ hq hp hc hx rfl hs
  simp_rw [he] at hz
  exact hz.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hp i hi).le (hx i hi)) hh h₀)

theorem factor_exp_time (a : Family V) (c : a.I → ℝ) (q v C t x : ℝ) (i : a.I) :
    childFactor a c q v i *
        (C * x ^ q * exp (-(t - a.duration i)) ^ ((1 - q) * v)) =
      C * (a.p i * exp ((q - 1) * log (a.p i / c i)) * x ^ q) *
        exp (-t) ^ ((1 - q) * v) := by
  unfold childFactor
  rw [← Real.exp_mul, ← Real.exp_mul]
  have hh := congrArg Real.exp (show
    (q - 1) * (v * a.duration i + log (a.p i / c i)) +
        -(t - a.duration i) * ((1 - q) * v) =
      (q - 1) * log (a.p i / c i) + -t * ((1 - q) * v) by ring)
  rw [exp_add, exp_add] at hh
  calc
    _ = C * (a.p i * x ^ q) * (exp ((q - 1) * (v * a.duration i +
        log (a.p i / c i))) * exp (-(t - a.duration i) * ((1 - q) * v))) := by ring
    _ = _ := by rw [hh]; ring

end JointCap
