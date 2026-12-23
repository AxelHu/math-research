import CutOverlaps.PacketGainAngleRate

/-! The number of bins charged to any one input interval grows
at most linearly in the number of candidates. After paying all
candidate tests the residual exponent is still positive. -/

noncomputable section
open Set MeasureTheory CutOverlaps Filter
namespace DistinctPressure.PacketGain.Probe
open Cells Decision Angles Components Phase Grid

variable {N B V R K : ℕ} {ε θ α β κ η C T : ℝ}

variable {A : Type*} {f : A → ℝ → ℝ}

theorem coefficients (d : Distortion.Data f Line.segment) (pc : 0 ≤ C) (L : ℝ)
    (pl : 0 ≤ L) :
    ∃ k : ℕ, 2*d.maximum*C^3 ≤ k ∧ ∀ r : ℕ, 0 < r → singleCost d C L r ≤ (k*r:ℕ) := by
  obtain ⟨k,high⟩ := exists_nat_ge (max (2*d.maximum*C^3) (singleCost d C L 1))
  refine ⟨k,(le_max_left _ _).trans high,?_⟩
  intro r hr
  have one : (1:ℝ) ≤ r := by exact_mod_cast hr
  have big := zero_le_one.trans d.large
  have lean := div_nonneg d.rate_nonneg log_two_pos.le
  have factor : 0 ≤ 2 * error d.maximum (d.rate / Real.log 2) (C^3) +
      (L + d.rate / Real.log 2) := by unfold error; positivity
  rw [Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans high) (by positivity))
  unfold singleCost cost
  push_cast
  linarith only [mul_le_mul_of_nonneg_left one factor]

theorem four_tolerance (x : ℝ) : tolerance (4*x) = (tolerance x)^4 := by
  rw [show 4*x = x+x+(x+x) by ring]
  simp only [tolerance_add]
  ring

theorem list_estimate (hn : 0 < N) (hr : 0 < R)
    (time : (V:ℝ) ≤ T*N) :
    (listSize V K B (K*R):ℝ) * (4*R^3) ≤
      (4*(T+1)*(2*K+1)^2)*(N:ℝ)*B*R^4 := by
  have one : (1:ℝ) ≤ N := by exact_mod_cast hn
  have many : (1:ℝ) ≤ R := by exact_mod_cast hr
  have a : (V:ℝ)+1 ≤ (T+1)*N := by linarith only [one,time]
  have b : 2*((K:ℝ)*R)+1 ≤ (2*K+1)*R := by linarith only [many]
  unfold listSize
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ (2*K+1)*B))
    b (by positivity) (mul_nonneg ((by positivity : (0:ℝ) ≤ V+1).trans a) (by positivity)))
    (by positivity)) (le_of_eq ?_)
  ring

theorem Accuracy.limit (a : Accuracy ε θ) (K : ℕ) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ V B R : ℕ, 0 < R → (V:ℝ) ≤ T*n →
      B*tolerance (θ*n) ≤ 1 → R*tolerance (a.κ*n) ≤ 1 →
      listSize V K B (K*R) * tolerance ((1-a.α)*n) ≤ allowance R/R := by
  let D : ℝ := 4*(T+1)*(2*K+1)^2
  filter_upwards [polynomial_payment a.margin D 1,eventually_gt_atTop 0]
    with n pay hn
  intro V B R hr time list card
  rw [pow_one] at pay
  have mark : (0:ℝ) < R := Nat.cast_pos.mpr hr
  have step := list_estimate (K := K) (B := B) hn hr time
  have split : (1-a.α)*n = (1-a.α-θ-4*a.κ)*n + θ*n + 4*(a.κ*n) := by ring
  rw [allowance,le_div_iff₀ mark,le_div_iff₀ (by positivity)]
  have power := pow_le_one₀ (mul_nonneg (Nat.cast_nonneg R)
    (tolerance_pos (a.κ*n)).le) card (n := 4)
  rw [mul_pow] at power
  have full : (listSize V K B (K*R):ℝ) * (4*R^3) * tolerance ((1-a.α)*n) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right step (tolerance_pos _).le).trans ?_
    rw [split,tolerance_add,tolerance_add,four_tolerance]
    calc
      _ = D*n*tolerance ((1-a.α-θ-4*a.κ)*n) * (B*tolerance (θ*n)) *
          (R^4*(tolerance (a.κ*n))^4) := by unfold D; ring
      _ ≤ 1*1*1 := mul_le_mul (mul_le_mul pay list (mul_nonneg (Nat.cast_nonneg _)
        (tolerance_pos _).le) zero_le_one) power
        (mul_nonneg (by positivity) (pow_nonneg (tolerance_pos _).le _)) (by norm_num)
      _ = 1 := by norm_num
  linarith only [full]

end DistinctPressure.PacketGain.Probe
