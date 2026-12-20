import ThreeIndicators.Line
import ThreeIndicators.Global

/-!
The sharp priority bound and two further optimal constants. The estimates
hold for every u ≥ 0, and the optimality arguments use explicit positive u.
-/

noncomputable section
namespace ThreeIndicators

def lineLoss (u : ℝ) := remainder u (clock (1+u) 1 1)

theorem remainder_antitone (u : ℝ) {a b : ℝ} (h : a ≤ b) :
    remainder u b ≤ remainder u a :=
  sub_le_sub (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) (sq_nonneg _)) le_rfl

theorem line_estimates {u : ℝ} (hu : 0 ≤ u) :
    gamma*u^3-delta*u^4 ≤ lineLoss u ∧ lineLoss u ≤ gamma*u^3 ∧
    lineLoss u ≤ gamma*u^3-delta*u^4+10*u^5 := by
  have hx : 0 < 1+u := by positivity
  have hm := minorant_le_clock hx zero_lt_one zero_lt_one
  have hM := stage_le_majorant hx zero_lt_one zero_lt_one
  rw [← clock_eq hx zero_lt_one zero_lt_one] at hM
  exact ⟨(quartic_lower hu).trans (remainder_antitone u hM),
    (remainder_antitone u hm).trans (cubic_upper hu),
    (remainder_antitone u hm).trans (fifth_upper hu)⟩

theorem small_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ u > 0, a*u < b := by
  refine ⟨b/(2*a),by positivity,?_⟩
  field_simp
  linarith only [hb]

theorem clock_sharp {c : ℝ}
    (h : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → clock x y z ≤ gain - c*penalty x y z) :
    c ≤ chi := by
  by_contra! hc
  obtain ⟨u,hu,he⟩ := small_step gamma_positive (sub_pos.mpr hc)
  have h₁ := mul_le_mul_of_nonneg_right
    (h (1+u) 1 1 zero_lt_one le_rfl (by linarith)) (sq_nonneg (1+u))
  have h₂ := (line_estimates hu.le).2.1
  unfold lineLoss remainder at h₂
  have hp : (1+u)^2*penalty (1+u) 1 1 = u^2 := by
    simpa using penalty_eq hu.le (le_refl 0)
  linarith only [h₁,h₂,mul_lt_mul_of_pos_right he (pow_pos hu 2),
    congrArg (fun t : ℝ => c*t) hp]

theorem clock_best :
    IsGreatest {c : ℝ | ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x →
      clock x y z ≤ gain - c*penalty x y z} chi :=
  ⟨fun _ _ _ hz hyz hxy => clock_bound hz hyz hxy,fun _ h => clock_sharp h⟩

theorem gamma_best :
    IsLeast {c : ℝ | ∀ u : ℝ, 0 ≤ u → lineLoss u ≤ c*u^3} gamma := by
  refine ⟨fun _ hu => (line_estimates hu).2.1,?_⟩
  intro c hc
  by_contra! hlt
  obtain ⟨u,hu,he⟩ := small_step delta_positive (sub_pos.mpr hlt)
  have hh := hc u hu.le
  linarith only [hh,(line_estimates hu.le).1,mul_lt_mul_of_pos_right he (pow_pos hu 3)]

theorem delta_best :
    IsLeast {d : ℝ | ∀ u : ℝ, 0 ≤ u → gamma*u^3-d*u^4 ≤ lineLoss u} delta := by
  refine ⟨fun _ hu => (line_estimates hu).1,?_⟩
  intro d hd
  by_contra! hlt
  obtain ⟨u,hu,he⟩ := small_step (by norm_num : (0:ℝ) < 10) (sub_pos.mpr hlt)
  have hh := hd u hu.le
  linarith only [hh,(line_estimates hu.le).2.2,mul_lt_mul_of_pos_right he (pow_pos hu 4)]

end ThreeIndicators
