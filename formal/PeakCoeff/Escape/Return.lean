import PeakCoeff.Window.HalfWidth

/-! Coboundary decomposition into alternating steps and returns.
The phase is arbitrary. The identities do not assume optimality. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real

def reward (s : ℕ) (δ d : ℝ) :=
  branchValue s δ (-contact s) (-contact s-d) -
    branchValue s δ (contact s) (-contact s-d)

def incoming (s : ℕ) (δ y : ℝ) :=
  if y<0 then branchValue s δ (contact s) y else branchValue s δ (-contact s) y

def adjusted (s : ℕ) (δ x y : ℝ) :=
  observable δ x - mean s δ + incoming s δ x - incoming s δ y

variable {s : ℕ} (hs : 3≤s)
include hs

theorem unshifted (δ : ℝ) : reward s δ 0 = -balance s δ := by
  rw [reward,sub_zero,←switch_difference hs,neg_sub]

theorem at_contact : reward s (threshold s) 0 = 0 := by
  rw [unshifted hs,balance_zero hs,neg_zero]

theorem return_lipschitz (δ x y : ℝ) :
    |reward s δ x-reward s δ y|≤2*rate s*|x-y| := by
  have h₁ := value_lip hs δ (-contact s) (-contact s-x) (-contact s-y)
  have h₂ := value_lip hs δ (contact s) (-contact s-x) (-contact s-y)
  rw [show -contact s-x-(-contact s-y)=-(x-y) by ring, abs_neg] at h₁ h₂
  unfold reward
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

theorem negative_step (δ x y : ℝ) (hx : x<0) (he : (s:ℝ)*x+π=y) :
    adjusted s δ x y =
      (if y<0 then reward s δ (-contact s-y) else 0) := by
  have h := recursion hs δ (-contact s) y (cos_neg _)
  have h' : -contact s+(y+ -contact s)/(s:ℝ)=x := by
    field_simp [(positive hs).ne']
    linarith only [he,contact_eq s]
  rw [h',neg_neg,candidate] at h
  unfold adjusted incoming
  rw [if_pos hx]
  split_ifs with hy
  · rw [reward,show -contact s-(-contact s-y)=y by ring,h]
    ring
  · rw [h]
    ring

theorem positive_step (δ x y : ℝ) (hx : 0<x) (hy : y<0) (he : (s:ℝ)*x-π=y) :
    adjusted s δ x y = 0 := by
  have h := recursion hs δ (contact s) y rfl
  have h' : contact s+(y+contact s)/(s:ℝ)=x := by
    field_simp [(positive hs).ne']
    linarith only [he,contact_eq s]
  rw [h',candidate] at h
  unfold adjusted incoming
  rw [if_neg hx.not_gt,if_pos hy,h]
  ring

end PeakEscape
