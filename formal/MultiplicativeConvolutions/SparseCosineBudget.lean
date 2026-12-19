import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The quantitative cosine loss in the Erdős–Kahane step: each phase
away from its nearest integer incurs a fixed multiplicative penalty,
so a large product permits only logarithmically many such phases. -/
noncomputable section
namespace MultiplicativeConvolutions.SparseCosineBudget
open Finset Set

theorem abs_cos_pi_eq_nearest {x : ℝ} (n : ℤ) (hn : |x-(n:ℝ)|≤1/2) :
    |Real.cos (Real.pi*x)|=Real.cos (Real.pi*|x-(n:ℝ)|) := by
  have hAbs : |Real.pi*x-(n:ℝ)*Real.pi|=Real.pi*|x-(n:ℝ)| := by
    calc
      _ = |Real.pi*(x-(n:ℝ))| := congrArg abs (by ring)
      _ = _ := by rw [abs_mul,abs_of_pos Real.pi_pos]
  have hAng : |Real.pi*x-(n:ℝ)*Real.pi|≤Real.pi/2 := by
    rw [hAbs]
    linarith only [mul_le_mul_of_nonneg_left hn Real.pi_pos.le]
  have hPos : 0≤Real.cos (Real.pi*x-(n:ℝ)*Real.pi) :=
    Real.cos_nonneg_of_mem_Icc (abs_le.mp hAng)
  have E := congrArg abs (Real.cos_sub_int_mul_pi (Real.pi*x) n)
  rw [abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul,abs_of_nonneg hPos] at E
  rw [←E,←Real.cos_abs,hAbs]

theorem cosine_penalty (x : ℝ) (n : ℤ) {u : ℝ}
    (hu : 0≤u) (h : u≤|x-(n:ℝ)|) (hn : |x-(n:ℝ)|≤1/2) :
    |Real.cos (Real.pi*x)|≤Real.cos (Real.pi*u) := by
  rw [abs_cos_pi_eq_nearest n hn]
  apply Real.strictAntiOn_cos.antitoneOn
  · constructor
    · positivity
    · have H := mul_le_mul_of_nonneg_left (h.trans hn) Real.pi_pos.le
      linarith only [H,Real.pi_pos]
  · constructor
    · positivity
    · have H := mul_le_mul_of_nonneg_left hn Real.pi_pos.le
      linarith only [H,Real.pi_pos]
  · exact mul_le_mul_of_nonneg_left h Real.pi_pos.le

theorem cosine_penalty_between_zero_one {u : ℝ} (hu : 0<u) (hu1 : u<1/2) :
    0<Real.cos (Real.pi*u) ∧ Real.cos (Real.pi*u)<1 := by
  have hU : Real.pi*u<Real.pi/2 := by
    linarith only [mul_lt_mul_of_pos_left hu1 Real.pi_pos]
  have hP : 0<Real.pi*u := mul_pos Real.pi_pos hu
  refine ⟨?_,?_⟩
  · rw [←Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨hP.le,by linarith only [hU,Real.pi_pos]⟩
      ⟨by positivity,by linarith only [Real.pi_pos]⟩ hU
  · rw [←Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hP.le,by linarith only [hU,Real.pi_pos]⟩ hP

variable {I : Type*}

theorem product_penalty_card_bound (S B : Finset I) (hB : B⊆S)
    (f : I→ℝ) {ρ : ℝ}
    (hf : ∀ i∈S,0≤f i ∧ f i≤1) (hbad : ∀ i∈B,f i≤ρ) :
    (∏ i∈S,f i)≤ρ^B.card := by
  classical
  have hP : (∏ i∈S,f i)≤ ∏ i∈S,(if i∈B then ρ else 1) :=
    Finset.prod_le_prod (fun i hi=>(hf i hi).1) fun i hi=>by
      by_cases hb : i∈B
      · rw [if_pos hb]; exact hbad i hb
      · rw [if_neg hb]; exact (hf i hi).2
  have hFilt : S.filter (fun i=>i∈B)=B := Finset.filter_mem_eq_inter.trans (inter_eq_right.mpr hB)
  rwa [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one,hFilt] at hP

theorem logarithmic_bad_phase_bound (S B : Finset I) (hB : B⊆S)
    (phase : I→ℝ) (nearest : I→ℤ) {u R δ : ℝ} (hu : 0<u) (hu1 : u<1/2)
    (hR : 0<R)
    (hbad : ∀ i∈B,u≤|phase i-(nearest i:ℝ)| ∧ |phase i-(nearest i:ℝ)|≤1/2)
    (hHit : R^(-δ)<∏ i∈S,|Real.cos (Real.pi*phase i)|) :
    (B.card:ℝ)<δ*Real.log R/(-Real.log (Real.cos (Real.pi*u))) := by
  obtain ⟨hρ0,hρ1⟩ := cosine_penalty_between_zero_one hu hu1
  have hProd := product_penalty_card_bound S B hB (fun i=>|Real.cos (Real.pi*phase i)|)
    (fun i _=>⟨abs_nonneg _,Real.abs_cos_le_one _⟩)
    (fun i hi=>cosine_penalty _ _ hu.le (hbad i hi).1 (hbad i hi).2)
  have hLog := Real.log_lt_log (Real.rpow_pos_of_pos hR _) (hHit.trans_le hProd)
  rw [Real.log_rpow hR,Real.log_pow] at hLog
  have hNeg := Real.log_neg hρ0 hρ1
  exact (lt_div_iff₀ (neg_pos.mpr hNeg)).mpr (by nlinarith only [hLog])

end MultiplicativeConvolutions.SparseCosineBudget
