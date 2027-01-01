import RMExit

/-! # Size of the detecting coefficient and the phase set -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace RareSteps


variable {ε z : ℝ}

/-- Consequences of a rare total probability ε for the odd steps.
The parameter a can later be set to exp(-h). -/
lemma root_estimates (r : Root ε z) {a : ℝ}
    (ha : 0 ≤ a) (hs : a ≤ 1/16) (he : ε ≤ a^2) :
    0 < 1+z ∧ 1+z ≤ 2*a ∧ 1/2 ≤ |z| ∧ ε ≤ 2*(1+z)^2 := by
  have hq : 0 < 1+z := by linarith only [r.inside]
  have hn : |z| ≤ 1 := (abs_le.mpr ⟨r.inside.le,by linarith only [r.neg]⟩)
  have ht : ε ≤ 1/2 := by nlinarith
  have heq : (1+z)^2 * (1-ε) = ε*|z| := by
    rw [abs_of_neg r.neg]
    linarith only [r.quadratic]
  have hp := mul_le_mul_of_nonneg_left hn r.small.le
  have hu : (1+z)^2 ≤ 2*ε := by
    linarith only [hp,heq,mul_le_mul_of_nonneg_left ht (sq_nonneg (1+z))]
  have h2 : 1+z ≤ 2*a := by nlinarith
  have h3 : 1/2 ≤ |z| := by rw [abs_of_neg r.neg]; linarith
  refine ⟨hq,h2,h3,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h3 r.small.le,heq,
    mul_nonneg (sq_nonneg (1+z)) r.small.le]

lemma inverse_gap {u : ℝ} (hu : 0 < u) :
    2*(1-u) ≤ (u^2)⁻¹-1 := by
  have h0 : 0 < u^2 := by positivity
  rw [le_sub_iff_add_le,← one_div,le_div_iff₀ h0]
  linarith only [mul_nonneg (sq_nonneg (1-u)) (show 0 ≤ 1+2*u by positivity)]

/-- Coefficient estimate after gathering the even and odd letters.
A is the sum of pᵢ aᵢ on the positive even step. B is the contribution
of the two odd letters to the subtracted sum. -/
lemma coefficient_lower {u q A B p D : ℝ}
    (hu : 0 < u) (hq : q = 1-u) (hq0 : 0 < q) (hs : q ≤ 1/8)
    (he : ε ≤ 2*q^2) (hp : 1/4 ≤ p)
    (ha : A ≤ 1/8) (hb : B ≤ 3*ε/2) (hd : 0 < D) (hd' : D ≤ 2) :
    q/8 ≤ p*((u^2)⁻¹-1-A*((u^2)⁻¹-u^2)-B)/D := by
  have hu' : u ≤ 1 := by linarith
  have hl := inverse_gap hu
  have heq : (u^2)⁻¹-u^2 = ((u^2)⁻¹-1)*(1+u^2) := by field_simp; ring
  have h1 : A*(1+u^2) ≤ 1/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1+u^2 by positivity),hu',hu]
  have hr : 0 ≤ (u^2)⁻¹-1 := by linarith
  have h2 : q ≤ (u^2)⁻¹-1-A*((u^2)⁻¹-u^2)-B := by
    rw [heq]
    linarith only [mul_le_mul_of_nonneg_right h1 hr,hl,hq,he,hb,hq0,
      mul_le_mul_of_nonneg_right hs hq0.le]
  rw [le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left hd' (show 0 ≤ q/8 by positivity)).trans
    ((show q/8*2 = (1/4)*q by ring).le.trans
      (mul_le_mul hp h2 hq0.le (by linarith only [hp])))

lemma witness_width {h volume : ℝ} (hh : 0 < h)
    (hA : h/2 ≤ h/4 + 4*h*volume + h/8) :
    1/32 ≤ volume := by
  apply le_of_mul_le_mul_left _ hh
  linarith only [hA]

lemma detected {a q h k ψ D : ℝ} (hh : 0 < h) (hk : 0 < k) (hu : k ≤ 2*h)
    (hs : q*a ≤ |ψ|) (hl : 1/4 ≤ |D|) :
    q*a/(8*h) ≤ |ψ/k*D| := by
  rw [abs_mul,abs_div,abs_of_pos hk]
  have hv : q*a/(2*h) ≤ |ψ|/k := by
    rw [div_le_div_iff₀ (by positivity) hk]
    exact mul_le_mul hs hu hk.le (abs_nonneg _)
  calc
    _ = q*a/(2*h) * (1/4) := by ring
    _ ≤ _ := mul_le_mul hv hl (by norm_num) (by positivity)

end RareSteps
end
