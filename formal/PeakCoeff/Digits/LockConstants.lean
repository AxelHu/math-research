import PeakCoeff.Digits.Tangent

/-! The endpoint test at π and the constants for the signed-angle
inequality. The strict tests at zero shift provide an open interval. -/

noncomputable section
namespace PeakDigits
open Real Set Filter Topology

theorem quarter_test : 0<gap (π/4) 0 π := by
  unfold gap
  rw [add_zero,add_zero,cos_pi,cos_pi_div_four,sin_pi_div_four]
  have hu : √2<10/7 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  nlinarith [pi_lt_d2,mul_lt_mul_of_pos_right pi_lt_d2 (show 0<√2 by positivity)]

theorem end_test {a : ℝ} (ha : 0<a) (ha' : a≤π/4) : 0<gap a 0 π := by
  have hm : 0≤gap a 0 (π/4) := by
    have hb : |(0:ℝ)| ≤ a/2 := by rw [abs_zero]; positivity
    have hh := (turn_range ha' hb).1
    have hu : π/4≤turn a 0 := by linarith
    have h := (gap_middle ha ha' hb).monotoneOn ⟨le_rfl,ha'.trans hu⟩ ⟨ha',hu⟩ ha'
    rwa [gap_zero] at h
  have hs := Real.strictMonoOn_sin.monotoneOn
    (show a ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith)
    (show π/4 ∈ Icc (-(π/2)) (π/2) by constructor <;> linarith) ha'
  have hq := quarter_test
  simp only [gap,add_zero] at hm hq ⊢
  linarith only [hm,hq,mul_le_mul_of_nonneg_left hs (show 0≤π-π/4 by linarith)]

def contact (s : ℕ) := π / ((s:ℝ)+1)
def edge (s : ℕ) := π / (s:ℝ)
def slope (s : ℕ) := sin (contact s) / ((s:ℝ)+1)
def tilt (s : ℕ) := cos (contact s) / ((s:ℝ)-1)
def jump (s : ℕ) := sin (contact s)/2 + contact s*tilt s

theorem contact_pos (s : ℕ) : 0<contact s := by unfold contact; positivity

theorem contact_eq (s : ℕ) : contact s*((s:ℝ)+1)=π :=
  div_mul_cancel₀ _ (by positivity : (s:ℝ)+1≠0)

theorem slope_eq (s : ℕ) : slope s*((s:ℝ)+1)=sin (contact s) :=
  div_mul_cancel₀ _ (by positivity : (s:ℝ)+1≠0)

variable {s : ℕ} (hs : 3≤s)
include hs

theorem real_base : (3:ℝ)≤s := by exact_mod_cast hs

theorem tilt_eq : tilt s*((s:ℝ)-1)=cos (contact s) :=
  div_mul_cancel₀ _ (by linarith [real_base hs] : (s:ℝ)-1≠0)

theorem contact_le : contact s≤π/4 := by
  exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith [real_base hs])

theorem contact_lt_edge : contact s<edge s := by
  exact div_lt_div_of_pos_left pi_pos (by linarith [real_base hs]) (by linarith)

theorem edge_le : edge s≤π/2 :=
  div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by linarith [real_base hs])

theorem slope_pos : 0<slope s := by
  have ha := contact_le hs
  exact div_pos (sin_pos_of_pos_of_lt_pi (contact_pos _) (by linarith [pi_pos])) (by positivity)

theorem gap_tests : 0<gap (contact s) 0 0 ∧ 0<gap (contact s) 0 (edge s) ∧
    0<gap (contact s) 0 π := by
  have ha := contact_pos s
  have he := contact_le hs
  have hδ : |(0:ℝ)|≤contact s/2 := by rw [abs_zero]; positivity
  have hb := contact_lt_edge hs
  have ht := (edge_le hs).trans (turn_range he hδ).1
  have h0 := gap_left he hδ ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha
  have h1 := gap_middle ha he hδ ⟨le_rfl,hb.le.trans ht⟩ ⟨hb.le,ht⟩ hb
  rw [gap_zero] at h0 h1
  exact ⟨h0,h1,end_test ha he⟩

end PeakDigits
