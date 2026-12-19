import PeakCoeff.Window.ThresholdRange

/-! The factor from the small contact angle is essential when
estimating the tail of the cosine series. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

theorem abs_tsum_bound {f g : ℕ → ℝ} {r : ℝ} (hf : Summable f)
    (hg : HasSum g r) (h : ∀ n, |f n|≤g n) : |∑' n,f n|≤r := by
  rw [←Real.norm_eq_abs,←hg.tsum_eq]
  apply (norm_tsum_le_tsum_norm hf.norm).trans
  exact hf.norm.tsum_le_tsum (fun n => by rw [Real.norm_eq_abs]; exact h _) hg.summable

variable {s : ℕ} (hs : 3≤s)
include hs

theorem first_cos : jumpCos s 0 = 2*sin (edge s)*sin (contact s/s) := by
  have h₀ : q s 0 = -contact s := q_even _ 0
  have h₁ : (q s 0 + (q s 0 - width s 0))/2 = -edge s := by
    rw [h₀,width,pow_one]
    have hp := positive hs
    field_simp
    linarith only [edge_eq hs,contact_eq s]
  have h₂ : (q s 0-(q s 0-width s 0))/2 = contact s/s := by
    rw [sub_sub_cancel,width,pow_one]
    ring
  rw [jumpCos,cos_sub_cos,h₁,h₂,sin_neg]
  ring

theorem sharp_cos_bound (n : ℕ) :
    |jumpCos s n|≤2*contact s*width s n := by
  have hp := width_pos hs n
  have ha := contact_pos s
  have he := abs_le.mp (q_abs s n).le
  have hb := width_bound hs n
  have h₁ : |sin ((q s n+(q s n-width s n))/2)|≤2*contact s :=
    abs_sin_le_abs.trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₂ : |sin ((q s n-(q s n-width s n))/2)|≤width s n/2 := by
    refine abs_sin_le_abs.trans ?_
    rw [sub_sub_cancel,abs_of_pos (half_pos hp)]
  rw [jumpCos,cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(2*contact s)*(width s n/2) := by gcongr
    _ = _ := by ring

theorem tail_width : HasSum (fun n : ℕ => width s (n+1))
    (rate s*(2*contact s/s)) := by
  convert geo_sum hs (2*contact s/s) using 1
  funext n
  rw [width,pow_succ',←div_div]

theorem A_tail : |A s-jumpCos s 0|≤2*contact s*(rate s*(2*contact s/s)) := by
  rw [A,(cos_summable hs).tsum_eq_zero_add,add_sub_cancel_left]
  exact abs_tsum_bound ((summable_nat_add_iff 1).2 (cos_summable hs))
    ((tail_width hs).mul_left (2*contact s)) (fun n => sharp_cos_bound hs (n+1))

theorem B_tail : |B s - sin (contact s)|≤rate s*(2*contact s) := by
  rw [B,add_sub_cancel_left]
  exact abs_tsum_bound (sin_summable hs) (width_sum hs) (sin_bound hs)

end PeakWindow
