import PeakFlat.GeometricSmallBall
import PeakFlat.PolynomialBarrierTails
import Mathlib.Tactic

/-! Uniform all-scale cap after the actual positive kernel, central
positivity, weighted window defect and the two tail regions are supplied.
The prefactor does not contain any inverse power of the defect. -/
noncomputable section
namespace PeakFlat.WindowCertificateCap
open Set PolynomialBarrierTails GeometricSmallBall

variable {A W : Type*} [NormedAddCommGroup W]
variable (T : ((A×W)→ℝ)→ₗ[ℝ] ((A×W)→ℝ))

theorem cap_from_signed_window (pos : Monotone T)
    {ρ : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1) (d k : ℕ)
    (F : ℝ→(A×W)→ℝ) (hF : Monotone F) (hRec : ∀ r,0≤r → F (ρ*r)=(ρ^d) • T (F r))
    (g : (A×W)→ℝ) {e R b C c D : ℝ}
    (he : 0≤e) (he₁ : e≤1) (hb : 0≤b) (hC : 0≤C) (hc : 0<c) (hD : 0≤D)
    (hStart : ∀ a y,F 1 (a,y)≤b*weight k y)
    (hMax : ∀ x,g x≤D) (hLower : ∃ B≥0,∀ x,-B*weight k x.2≤g x)
    (hDef : ∀ x,|T g x-g x|≤e*weight k x.2)
    (hCentral : ∀ a y,‖y‖≤R → c≤g (a,y))
    (hGlobal : ∀ a y,T (fun z=>weight k z.2) (a,y)≤C*weight k y)
    (hTail : ∀ a y,R<‖y‖ → T (fun z=>weight k z.2) (a,y)≤weight k y/4)
    (hα : 0≤(d:ℝ)-(((1+4*C)/c)/(-Real.log ρ))*e) :
    ∀ r∈Ioc (0:ℝ) 1,∀ a y,
      F r (a,y) ≤ (b*(1+2*((1+4*C)/c)*(D+4))*(ρ⁻¹)^(d:ℝ))*
        r^((d:ℝ)-(((1+4*C)/c)/(-Real.log ρ))*e) := by
  let β := (1+4*C)/c
  have hβ : 0≤β := by dsimp only [β]; positivity
  let h (z : A×W) := weight k z.2
  have hSplit (x : A×W) : (0≤g x ∧ h x+4*T h x≤β*g x) ∨ T h x≤h x/4 := by
    rcases x with ⟨a,y⟩
    by_cases hy : ‖y‖≤R
    · have h₁ := hCentral a y hy
      refine Or.inl ⟨hc.le.trans h₁,?_⟩
      have h₂ := hGlobal a y
      have h₃ := mul_le_mul_of_nonneg_left h₁ hβ
      have h₄ : β*c=1+4*C := div_mul_cancel₀ _ hc.ne'
      change weight k y+4*T h (a,y)≤β*g (a,y)
      linarith only [h₂,h₃,h₄,weight_le_one k y,
        mul_le_mul_of_nonneg_left (weight_le_one k y) hC]
    · exact Or.inr (hTail a y (lt_of_not_ge hy))
  have hGeo := geometric_probability_barrier T pos hρ d F hRec h g he he₁ hb hβ
    (fun z=>(weight_pos _ _).le) (fun z=>weight_le_one _ _)
    (fun z=>hStart z.1 z.2) hMax hLower hDef hSplit
  let H := b*(1+2*β*(D+4))
  have hH : 0≤H := by dsimp only [H]; positivity
  have hGeo' (n : ℕ) (x : A×W) :
      F (ρ^n) x≤H*(ρ^n)^((d:ℝ)-(β/(-Real.log ρ))*e) :=
    (hGeo n x).trans (mul_le_mul_of_nonneg_left (geometric_loss_linear_in_defect hρ hρ₁ he hβ d n) hH)
  intro r hr a y
  have hP := geometric_to_all_radii hρ hρ₁ hH hα F hF hGeo' r hr (a,y)
  refine hP.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hH) (Real.rpow_nonneg hr.1.le _))
  have hlog : 0< -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ₁)
  have hβ' : (d:ℝ)-(β/(-Real.log ρ))*e≤d :=
    sub_le_self _ (mul_nonneg (div_nonneg hβ hlog.le) he)
  exact Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hρ).mpr hρ₁.le) hβ'

#print axioms cap_from_signed_window
end PeakFlat.WindowCertificateCap
