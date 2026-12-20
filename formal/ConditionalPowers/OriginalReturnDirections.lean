import ConditionalPowers.OriginalReturnPowers

/-! Two near-identity motions with close normalized displacements.
A power of the smaller motion enters a ball strictly closer to the
larger motion than the identity is. -/

noncomputable section
open Set Topology
namespace ConditionalPowers.OriginalRotationTopology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Subgroup (Rot V)}

def direction (x : K) := ‖step x‖⁻¹ • step x

theorem direction_norm {x : K} (h : x ≠ 1) : ‖direction x‖ = 1 := by
  rw [direction,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (step_ne_zero h))]

theorem recover {x : K} (h : x ≠ 1) : ‖step x‖ • direction x = step x := by
  rw [direction,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (step_ne_zero h)),one_smul]

theorem floor_scale {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∃ n : ℕ, n*r ≤ t ∧ t - n*r < r := by
  let n := ⌊t/r⌋₊
  refine ⟨n,(le_div_iff₀ hr).mp (Nat.floor_le (div_pos ht hr).le),?_⟩
  have h := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t/r))
  change t < ((n : ℝ)+1)*r at h
  linarith

theorem direction_close {x y : K} (hx : x ≠ 1) (hy : y ≠ 1)
    (small : ‖step x‖ ≤ 1/4) (ratio : ‖step y‖ < ‖step x‖/4)
    (along : dist (direction y) (direction x) < 1/4) :
    ∃ n : ℕ, ‖step (y^n) - step x‖ ≤ 3/4 * ‖step x‖ := by
  let t := ‖step x‖
  let r := ‖step y‖
  have ht : 0 < t := norm_pos_iff.mpr (step_ne_zero hx)
  have hr : 0 < r := norm_pos_iff.mpr (step_ne_zero hy)
  obtain ⟨n,hn,round⟩ := floor_scale ht hr
  let a : ℝ := n*r
  have ha : 0 ≤ a := by unfold a; positivity
  have hat : a ≤ t := hn
  have e1 : ‖step (y^n) - (n : ℝ) • step y‖ ≤ t/4 := by
    apply (step_pow_error y n).trans
    change a^2 ≤ t/4
    have ht' : t ≤ 1/4 := small
    nlinarith
  have e2 : ‖(n : ℝ) • step y - step x‖ ≤ t/4 + t/4 := by
    have decomp : (n : ℝ) • step y - step x =
        a • (direction y - direction x) - (t-a) • direction x := by
      rw [smul_sub,sub_smul,sub_sub_sub_cancel_right]
      change _ = (n*r) • direction y - t • direction x
      rw [mul_smul,show r • direction y = step y from recover hy,
        show t • direction x = step x from recover hx]
    rw [decomp]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg ha,←dist_eq_norm]
      exact (mul_le_mul hat along.le dist_nonneg ht.le).trans_eq (by ring)
    · rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hat),direction_norm hx,mul_one]
      exact round.le.trans ratio.le
  refine ⟨n,?_⟩
  rw [←sub_add_sub_cancel (step (y^n)) ((n : ℝ) • step y) (step x)]
  exact ((norm_add_le _ _).trans (add_le_add e1 e2)).trans_eq
    (by change t/4+(t/4+t/4) = 3/4*t; ring)

end ConditionalPowers.OriginalRotationTopology
