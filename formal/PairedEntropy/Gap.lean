import PairedEntropy.Energy

/-! A downstream window may start late. Only the unpaired spatial steps cost full ambient entropy. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {l m J : ℕ} {d q b s H W η X Z r t C α : ℝ}

/-- H is the spatial length to be estimated, in nats. W is one angular
block length. The quotient q may be any number ≤ d−1. -/
theorem free_gap (A : Plan l m J) (hW : W = m*b)
    (hb : 0 ≤ b) (hq : q ≤ d-1) (he : 0 ≤ η)
    (hlength : J*b ≤ H)
    (hx : (s-1)*H - α ≤ X-r) (hz : (q-4*η)*W ≤ Z-t)
    (hc : 2*log 2 + C ≤ (d-1+η)*b) (hr : d*exp (-b) ≤ η*b) :
    (s+q-d-6*η)*H - α - ((J:ℝ)-↑(l*m:ℕ))*(d*b) ≤ defect l m J X Z r t C d b := by
  have h₀ : (↑(l*m:ℕ):ℝ) ≤ J := by exact_mod_cast A.length
  have h₁ := (mul_le_mul_of_nonneg_right h₀ hb).trans hlength
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ d-1-q by linarith)
  have h₃ := mul_le_mul_of_nonneg_left h₁ he
  have h₄ := mul_le_mul_of_nonneg_left hlength he
  subst W
  have h₅ := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) l)
  have h₆ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (l*m))
  have h₇ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) J)
  unfold defect lowerFree upperFree
  push_cast at *
  linarith only [hx,h₂,h₃,h₄,h₅,h₆,h₇]

theorem window_gap (A : Plan l m J) (hb : 0 ≤ b) (hq : q ≤ d-1)
    (he : 0 ≤ η) (hh : 0 ≤ H) (hgap : d+9*η ≤ s+q)
    (hlength : J*b ≤ H) (hlost : ((J:ℝ)-↑(l*m:ℕ))*(d*b) ≤ η*H)
    (hx : (s-1)*H - η*H ≤ X-r) (hz : (q-4*η)*(m*b) ≤ Z-t)
    (hc : 2*log 2 + C ≤ (d-1+η)*b) (hr : d*exp (-b) ≤ η*b) :
    η*H ≤ defect l m J X Z r t C d b := by
  have h := free_gap A rfl hb hq he hlength hx hz hc hr
  linarith only [h,hlost,mul_le_mul_of_nonneg_right hgap hh]

end PairedEntropy
