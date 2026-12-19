import PeakCoeff.Window.ThresholdSeries

/-! Pairing consecutive cosine terms proves positivity as well as
a uniform upper bound. The principal arctangent is the matching phase. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real

def paired (s k : ℕ) := jumpCos s (2*k) + jumpCos s (2*k+1)

variable {s : ℕ} (hs : 3≤s)
include hs

theorem paired_sum : HasSum (paired s) (A s) := by
  have he : Summable (fun k => jumpCos s (2*k)) :=
    (cos_summable hs).comp_injective (i:=fun k => 2*k) (by intro i j h; dsimp at h; omega)
  have ho : Summable (fun k => jumpCos s (2*k+1)) :=
    (cos_summable hs).comp_injective (i:=fun k => 2*k+1) (by intro i j h; dsimp at h; omega)
  unfold A
  rw [←tsum_even_add_odd (f:=jumpCos s) he ho]
  exact he.hasSum.add ho.hasSum

theorem pair_bounds (k : ℕ) : 0<paired s k ∧ paired s k≤width s (2*k) := by
  have h₁ := width_step hs (2*k)
  have h₂ := width_pos hs (2*k+1)
  have h₃ := width_bound hs (2*k)
  have h₄ := contact_pos s
  have h₅ := contact_le hs
  have h₆ := cos_pos_of_mem_Ioo (x:=contact s) (by constructor <;> linarith [pi_pos])
  have hc := strictAntiOn_cos
    (show contact s+width s (2*k+1) ∈ Set.Icc 0 π by constructor <;> linarith)
    (show contact s+width s (2*k) ∈ Set.Icc 0 π by constructor <;> linarith)
    (by linarith)
  have hd := strictAntiOn_cos
    (show contact s-width s (2*k+1)∈ Set.Icc 0 π by constructor <;> linarith)
    (show contact s ∈ Set.Icc 0 π by constructor <;> linarith)
    (by linarith)
  have h₇ := mul_le_of_le_one_right h₆.le (cos_le_one (width s (2*k+1)))
  constructor
  · rw [paired,jumpCos,jumpCos,q_even,q_odd,cos_neg,show -contact s-width s (2*k) =
        -(contact s+width s (2*k)) by ring,cos_neg]
    rw [cos_add (contact s) (width s (2*k+1))] at hc
    rw [cos_sub]
    linarith only [hc,h₇]
  · have he := (le_abs_self _).trans (cos_bound hs (2*k))
    rw [paired,show jumpCos s (2*k+1)=cos (q s (2*k+1))-cos (q s (2*k+1)-width s (2*k+1)) by rfl,q_odd]
    linarith only [he,hd]

theorem A_pos : 0<A s := by
  rw [←(paired_sum hs).tsum_eq]
  exact (paired_sum hs).summable.tsum_pos (fun k => (pair_bounds hs k).1.le) 0
    (pair_bounds hs 0).1

theorem even_width_sum : HasSum (fun k => width s (2*k))
    (2*contact s*s/((s:ℝ)^2-1)) := by
  have hp := positive hs
  have ht := large hs
  have hl : 1<(s:ℝ)^2 := one_lt_pow₀ ht (by decide)
  have hd := sub_pos.mpr hl
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr (sq_nonneg (s:ℝ)))
    (inv_lt_one_of_one_lt₀ hl)).mul_left (2*contact s/(s:ℝ))
  convert hg using 1
  · funext k
    rw [width,pow_succ',pow_mul,←div_div,inv_pow,←div_eq_mul_inv]
  · field_simp

theorem A_upper : A s ≤ (3/4)*contact s := by
  have h₀ := (paired_sum hs).summable.tsum_le_tsum (fun k => (pair_bounds hs k).2)
    (even_width_sum hs).summable
  rw [(paired_sum hs).tsum_eq,(even_width_sum hs).tsum_eq] at h₀
  have ht : 1<(s:ℝ)^2 := one_lt_pow₀ (large hs) (by decide)
  refine h₀.trans ((div_le_iff₀ (sub_pos.mpr ht)).mpr ?_)
  have h : 2*(s:ℝ) ≤ (3/4)*((s:ℝ)^2-1) := by nlinarith [real_base hs]
  linarith only [mul_le_mul_of_nonneg_right h (contact_pos s).le]

theorem A_lt_B : A s < B s := by
  have he := sine_chord (contact_pos s).le
    ((contact_le hs).trans (by linarith [pi_pos] : π/4≤π/3))
  linarith only [A_upper hs,contact_pos s,he,B_lower hs]

theorem angle_range : 0<threshold s ∧ threshold s<π/4 := by
  have hp := B_pos hs
  unfold threshold
  rw [←arctan_one]
  exact ⟨arctan_pos.mpr (div_pos (A_pos hs) hp),
    arctan_strictMono ((div_lt_one hp).mpr (A_lt_B hs))⟩

theorem threshold_match : Match s (threshold s) := by
  unfold Match
  rw [←sub_eq_zero,switch_difference hs,balance]
  have hc := cos_pos_of_mem_Ioo (x:=threshold s) (by
    obtain ⟨h₁,h₂⟩ := angle_range hs
    constructor <;> linarith [pi_pos])
  have he : tan (threshold s)=A s/B s := tan_arctan _
  rw [Real.tan_eq_sin_div_cos,div_eq_div_iff hc.ne' (B_pos hs).ne'] at he
  linarith

theorem endpoint_branch : ∃ V, Branch s (threshold s) V :=
  global_match hs (threshold_match hs) ⟨(angle_range hs).1.le,(angle_range hs).2.le⟩

end PeakWindow
