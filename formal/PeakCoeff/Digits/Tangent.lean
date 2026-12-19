import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Three exact tests for a supporting tangent to a shifted cosine.
This is also useful away from the symmetric phase. -/

noncomputable section
namespace PeakDigits
open Real Set

def gap (a η u : ℝ) := cos (a+η) - (u-a)*sin (a+η) - cos (u+η)

def turn (a η : ℝ) := π-a-2*η

theorem gap_zero (a η : ℝ) : gap a η a = 0 := by simp [gap]

theorem gap_continuous (a η : ℝ) : Continuous (gap a η) := by
  unfold gap
  fun_prop

theorem gap_deriv (a η u : ℝ) : deriv (gap a η) u =
    2 * sin ((u-a)/2) * cos ((u+a+2*η)/2) := by
  have h := ((((hasDerivAt_id' u).sub_const a).mul_const (sin (a+η))).const_sub
    (cos (a+η))).sub (((hasDerivAt_id' u).add_const η).cos)
  refine h.deriv.trans ?_
  rw [show -(1*sin (a+η))- -sin (u+η)*1 =
    sin (u+η)-sin (a+η) by ring,sin_sub_sin]
  ring_nf

variable {a η : ℝ} (ha : 0<a) (ha' : a≤π/4) (he : |η|≤a/2)
include ha ha' he

omit ha in
theorem turn_range : π/2≤turn a η ∧ turn a η≤π := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  unfold turn
  constructor <;> linarith

omit ha in
theorem gap_left : StrictAntiOn (gap a η) (Icc 0 a) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (gap_continuous a η).continuousOn
  rw [interior_Icc]
  rintro u ⟨hu,hu'⟩
  rw [gap_deriv]
  obtain ⟨hl,hr⟩ := abs_le.mp he
  have h₁ := sin_neg_of_neg_of_neg_pi_lt (show (u-a)/2<0 by linarith) (by linarith)
  have h₂ := cos_pos_of_mem_Ioo (show (u+a+2*η)/2 ∈ Ioo (-(π/2)) (π/2) by
    constructor <;> linarith)
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h₁) h₂

theorem gap_middle : StrictMonoOn (gap a η) (Icc a (turn a η)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (gap_continuous a η).continuousOn
  rw [interior_Icc]
  rintro u ⟨hu,hu'⟩
  rw [gap_deriv]
  obtain ⟨hl,hr⟩ := abs_le.mp he
  unfold turn at hu'
  have h₁ := sin_pos_of_pos_of_lt_pi (show 0<(u-a)/2 by linarith) (by linarith)
  have h₂ := cos_pos_of_mem_Ioo (show (u+a+2*η)/2 ∈ Ioo (-(π/2)) (π/2) by
    constructor <;> linarith)
  exact mul_pos (mul_pos (by norm_num) h₁) h₂

theorem gap_right : StrictAntiOn (gap a η) (Icc (turn a η) π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (gap_continuous a η).continuousOn
  rw [interior_Icc]
  rintro u ⟨hu,hu'⟩
  rw [gap_deriv]
  obtain ⟨hl,hr⟩ := abs_le.mp he
  unfold turn at hu
  have h₁ := sin_pos_of_pos_of_lt_pi (show 0<(u-a)/2 by linarith) (by linarith)
  have h₂ := cos_neg_of_pi_div_two_lt_of_lt (show π/2<(u+a+2*η)/2 by linarith)
    (by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) h₁) h₂

theorem gap_support (hp : 0≤gap a η π) {u : ℝ} (hu : u∈Icc 0 π) : 0≤gap a η u := by
  obtain ⟨hl,hr⟩ := turn_range ha' he
  rcases le_total u a with h|h
  · have hm := (gap_left ha' he).antitoneOn ⟨hu.1,h⟩ ⟨ha.le,le_rfl⟩ h
    rwa [gap_zero] at hm
  rcases le_total u (turn a η) with h'|h'
  · have hm := (gap_middle ha ha' he).monotoneOn ⟨le_rfl,h.trans h'⟩ ⟨h,h'⟩ h
    rwa [gap_zero] at hm
  exact hp.trans ((gap_right ha ha' he).antitoneOn ⟨h',hu.2⟩ ⟨hr,le_rfl⟩ hu.2)

theorem gap_far {b r u : ℝ} (hb : a≤b) (hbp : b≤π/2)
    (h₁ : r≤gap a η b) (h₂ : r≤gap a η π) (hu : u∈Icc b π) : r≤gap a η u := by
  obtain ⟨hl,hr⟩ := turn_range ha' he
  rcases le_total u (turn a η) with h|h
  · exact h₁.trans ((gap_middle ha ha' he).monotoneOn ⟨hb,hbp.trans hl⟩
      ⟨hb.trans hu.1,h⟩ hu.1)
  exact h₂.trans ((gap_right ha ha' he).antitoneOn ⟨h,hu.2⟩ ⟨hr,le_rfl⟩ hu.2)

end PeakDigits
