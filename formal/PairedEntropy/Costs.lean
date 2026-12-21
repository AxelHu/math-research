import PairedEntropy.Gap

/-! Transfer exponential tails under the original law, uniformly in the number of cells. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {l m J : ℕ} {d b H X Z p F a eX eY eW : ℝ}

def prefactor (d F p : ℝ) := (2*d+4*d/p)*F

theorem error_bound (A : Plan l m J) (hd : 0 ≤ d) (hb : 0 ≤ b) (hf : 0 ≤ F) (hp : 0 < p)
    (ht : J*b ≤ H)
    (hx : 0 ≤ X) (hx' : X ≤ d*H) (hz : 0 ≤ Z) (hz' : Z ≤ d*(m*b))
    (he : eX ≤ F*exp (-a*H)) (he' : eY ≤ F*exp (-a*H)) (hw : eW ≤ F*exp (-a*H)) :
    errors l J X Z eX eY eW p d b ≤ prefactor d F p * H * exp (-a*H) := by
  have hj := Nat.cast_nonneg (α:=ℝ) J
  have hl := Nat.cast_nonneg (α:=ℝ) l
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hs : l*Z ≤ d*H := by
    have h₁ : (l:ℝ)*m ≤ J := by exact_mod_cast A.length
    have h₂ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₁ hb).trans ht) hd
    linarith only [h₂,mul_le_mul_of_nonneg_left hz' hl]
  have ht₁ : 2*(d*b)*J ≤ 2*d*H := by linarith only [mul_le_mul_of_nonneg_left ht hd]
  have hz₁ : 0 ≤ H := (mul_nonneg hj hb).trans ht
  have hn : 0 ≤ F*exp (-a*H) := by positivity
  have ha : X*eX ≤ d*H*(F*exp (-a*H)) :=
    (mul_le_mul_of_nonneg_left he hx).trans (mul_le_mul_of_nonneg_right hx' hn)
  have ha' : (l:ℝ)*(Z*eY) ≤ d*H*(F*exp (-a*H)) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left he' (mul_nonneg hl hz)).trans
      (mul_le_mul_of_nonneg_right hs hn)
  have ha'' : 2*(d*b)*J*(eW/(p/2)) ≤ 2*d*H*(F*exp (-a*H)/(p/2)) :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw (half_pos hp).le)
      (by positivity)).trans (mul_le_mul_of_nonneg_right ht₁ (by positivity))
  unfold errors prefactor
  apply (add_le_add (add_le_add ha ha') ha'').trans_eq
  field_simp
  ring

theorem width_tail {U : ℝ} (ha : 0 ≤ a) (hu : 0 < U) (hw : H ≤ U * (m*b))
    (hf : 0 ≤ F) :
    F*exp (-a*(m*b)) ≤ F*exp (-(a/U)*H) := by
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hf
  rw [←neg_div,div_mul_eq_mul_div,le_div_iff₀ hu]
  linarith only [mul_le_mul_of_nonneg_left hw ha]

end PairedEntropy
