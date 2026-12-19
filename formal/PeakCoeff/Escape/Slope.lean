import PeakCoeff.Escape.Margin

/-! A lower slope bound by comparing just the first inverse steps
and summing the Lipschitz constants for the remaining steps. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Set

def argument (s : ℕ) (δ d : ℝ) := δ+middle s-d/(s:ℝ)
def factor (s : ℕ) := 2*rate s/(s:ℝ)^2

variable {s : ℕ} (hs : 3≤s)
include hs

theorem factor_pos : 0<factor s := by
  have := rate_pos hs
  have := positive hs
  unfold factor
  positivity

theorem first_step (δ d : ℝ) :
    reward s δ d =
      2*sin (edge s)*sin (argument s δ d) +
      branchValue s δ (contact s) (left s-d/(s:ℝ)) -
      branchValue s δ (-contact s) (contact s-d/(s:ℝ)) := by
  have ha : -contact s+(-contact s-d+ -contact s)/(s:ℝ)=left s-d/(s:ℝ) := by
    rw [←pull_left hs,pull]
    field_simp [(positive hs).ne']
    linarith only [contact_eq s]
  have hb : contact s+(-contact s-d+contact s)/(s:ℝ)=contact s-d/(s:ℝ) := by ring
  rw [reward,recursion hs δ (-contact s) _ (cos_neg _),
    recursion hs δ (contact s) _ rfl,neg_neg,ha,hb,candidate,candidate,
    observable,observable]
  have he : left s-d/(s:ℝ)+δ=argument s δ d-edge s := by
    unfold left argument middle
    ring
  have hf : contact s-d/(s:ℝ)+δ=argument s δ d+edge s := by
    unfold argument middle
    ring
  rw [he,hf,cos_sub,cos_add]
  ring

theorem steep {δ x y : ℝ} (hx : argument s δ x∈smallArc s)
    (hy : argument s δ y∈smallArc s) (hlt : x<y) :
    factor s*(y-x)<reward s δ x-reward s δ y := by
  have hp := positive hs
  have hlt' := div_lt_div_of_pos_right hlt hp
  have hm := secant_margin hs hy hx (by unfold argument; linarith only [hlt'])
  have hd : argument s δ x-argument s δ y=y/(s:ℝ)-x/(s:ℝ) := by
    unfold argument
    ring
  rw [hd] at hm
  have hl (h w : ℝ) :
      |branchValue s δ h (w-x/(s:ℝ))-branchValue s δ h (w-y/(s:ℝ))|
        ≤ rate s*(y/(s:ℝ)-x/(s:ℝ)) := by
    simpa only [sub_sub_sub_cancel_left,abs_of_pos (sub_pos.mpr hlt')]
      using value_lip hs δ h (w-x/(s:ℝ)) (w-y/(s:ℝ))
  have h₁ := (abs_le.mp (hl (contact s) (left s))).1
  have h₂ := (abs_le.mp (hl (-contact s) (contact s))).2
  have he : (s:ℝ)*(factor s*(y-x))=2*rate s*(y/(s:ℝ)-x/(s:ℝ)) := by
    unfold factor
    field_simp
  rw [first_step hs,first_step hs]
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [he]
  linarith only [hm,mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le]

end PeakEscape
