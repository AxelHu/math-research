import RMExit

/-! # Direct extinction estimate for the odd-step example -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace RareSteps


variable {ε u : ℝ}

lemma survives_unit (hl : 0 ≤ ε) (hu : ε ≤ 1) (n : ℕ) (j : ℤ) :
    0 ≤ survives ε n j ∧ survives ε n j ≤ 1 := by
  have hp : 0 ≤ (1-ε)/2 := by linarith
  have hq : 0 ≤ ε/2 := by positivity
  induction n generalizing j with
  | zero => unfold survives; split <;> simp
  | succ n ih =>
    rw [survives]
    split
    · simp
    have hs (y : ℤ) (a : ℝ) (ha : 0 ≤ a) :=
      And.intro (mul_nonneg ha (ih y).1) (mul_le_mul_of_nonneg_left (ih y).2 ha)
    unfold step
    constructor <;> linarith only [hs (j-2) _ hp,hs (j+2) _ hp,
      hs (j-1) _ hq,hs (j+1) _ hq]

def discount (u : ℝ) := (1+(1-u)^2/2)⁻¹

lemma discount_range (h : u < 1) :
    0 < discount u ∧ discount u < 1 ∧ discount u * (1+(1-u)^2/2) = 1 := by
  have hp : 0 < 1-u := sub_pos.mpr h
  have hu : 1 < 1+(1-u)^2/2 := by linarith [sq_pos_of_pos hp]
  unfold discount
  refine ⟨by positivity,inv_lt_one_of_one_lt₀ hu,inv_mul_cancel₀ ?_⟩
  linarith

def weight (u : ℝ) (j : ℤ) := u^(j+2).toNat

lemma weight_gain (_hl : 0 ≤ ε) (hu : ε ≤ 1) (hu0 : 0 < u) (hu1 : u < 1)
    {j : ℤ} (hj : 0 ≤ j) :
    (1+(1-u)^2/2)*weight u j ≤ step ε (weight u) j := by
  have h1 : (1+(1-u)^2/2)*u^2 ≤ (u+u^3)/2 := by
    linarith only [mul_nonneg hu0.le (pow_nonneg (sub_nonneg.mpr hu1.le) 3)]
  have h2 : (u+u^3)/2 ≤ (1+u^4)/2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu1.le)
      (sub_nonneg.mpr (pow_le_one₀ hu0.le hu1.le : u^3 ≤ 1))]
  have h3 := (mul_le_mul_of_nonneg_left
    (show (1+(1-u)^2/2)*u^2 ≤ (1-ε)/2*(1+u^4)+ε/2*(u+u^3) by
      linarith only [h1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu)])
    (pow_nonneg hu0.le j.toNat))
  simp only [step,weight]
  rw [show (j-2+2).toNat = j.toNat by omega,
      show (j+2+2).toNat = j.toNat+4 by omega,
      show (j-1+2).toNat = j.toNat+1 by omega,
      show (j+1+2).toNat = j.toNat+3 by omega,
      show (j+2).toNat = j.toNat+2 by omega]
  simp only [pow_add,pow_one]
  linarith only [h3]

/-- A finite survival bound. Taking 1-u proportional to n^(-1/2)
makes the coefficient bounded below by an absolute positive constant. -/
theorem survival_bound (hl : 0 ≤ ε) (hu : ε ≤ 1) (hu0 : 0 < u) (hu1 : u < 1)
    (n : ℕ) (j : ℤ) :
    (1-discount u ^ n)*survives ε n j ≤ 1-weight u j := by
  have hp : 0 ≤ (1-ε)/2 := by linarith
  have hq : 0 ≤ ε/2 := by positivity
  obtain ⟨hpos,hle,he⟩ := discount_range hu1
  induction n generalizing j with
  | zero => simpa using (sub_nonneg.mpr (show weight u j ≤ 1 from pow_le_one₀ hu0.le hu1.le))
  | succ n ih =>
    have hj' : weight u j ≤ 1 := pow_le_one₀ hu0.le hu1.le
    rcases lt_or_ge j 0 with h|h
    · simpa [survives,h] using sub_nonneg.mpr hj'
    have hx : (1-discount u ^ n)*survives ε (n+1) j ≤
        1-(1+(1-u)^2/2)*weight u j := by
      rw [survives,if_neg (not_lt.mpr h)]
      have hm := weight_gain hl hu hu0 hu1 h
      unfold step at hm ⊢
      linarith only [hm,mul_le_mul_of_nonneg_left (ih (j-2)) hp,
        mul_le_mul_of_nonneg_left (ih (j+2)) hp,mul_le_mul_of_nonneg_left (ih (j-1)) hq,
        mul_le_mul_of_nonneg_left (ih (j+1)) hq]
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hx hpos.le,
      congrArg (fun x : ℝ ↦ x * weight u j) he,
      mul_le_mul_of_nonneg_left (survives_unit hl hu (n+1) j).2 (sub_nonneg.mpr hle.le)]

theorem extinction (hl : 0 ≤ ε) (hu : ε ≤ 1) :
    Tendsto (fun n ↦ survives ε n 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro a ha
  let u := 1-min (a/8) (1/2)
  have hpos : 0 < u := by unfold u; linarith only [min_le_right (a/8) (1/2)]
  have hlt : u < 1 := by
    unfold u
    linarith only [lt_min (show (0:ℝ)<a/8 by positivity) (show (0:ℝ)<1/2 by norm_num)]
  have he : 1-u^2 < a/2 := by
    have hb : 1-u ≤ a/8 := by unfold u; linarith only [min_le_left (a/8) (1/2)]
    linarith only [ha,hb,sq_nonneg (1-u)]
  have hd := discount_range hlt
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one hd.1.le hd.2.1
  filter_upwards [hv.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (survives_unit hl hu n 0).1]
  have hB := survival_bound hl hu hpos hlt n 0
  rw [weight,show ((0:ℤ)+2).toNat = 2 by decide] at hB
  linarith only [he,hB,mul_le_mul_of_nonneg_right hn.le (survives_unit hl hu n 0).1]

theorem overshoot {z : ℝ} (r : Root ε z) :
    Tendsto (fun n ↦ exitOne ε n 0) atTop (𝓝 (1+z)) :=
  exit_limit r (extinction r.small.le r.upper.le)

end RareSteps
end
