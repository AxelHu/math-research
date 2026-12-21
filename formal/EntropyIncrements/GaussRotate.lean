import EntropyIncrements.GaussBase

/-!
# Rotation of the standard Gaussian pair

The two-dimensional law is identified by all of its one-dimensional
characteristic functions. Signs and the cases of zero coefficients are
included in the same calculation.
-/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace EntropyIncrements.Gauss

theorem std_id : (∫ z : ℝ, z ∂std) = 0 :=
  integral_id_gaussianReal

theorem std_sq : (∫ z : ℝ, z^2 ∂std) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa using hv

theorem std_mem : MemLp (fun x : ℝ => x) 2 std :=
  memLp_id_gaussianReal' 2 (by simp)

private theorem char_one (L : StrongDual ℝ ℝ) :
    charFunDual std L = Complex.exp (-(L 1 : ℂ)^2 / 2) := by
  have h : charFunDual std L = charFun std (L 1) := by
    rw [charFunDual_apply, charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with t
    have ht : L t = t * L 1 := by simpa using map_smul L t (1 : ℝ)
    rw [ht, Complex.ofReal_mul, mul_comm (t : ℂ)]
  rw [h, charFun_gaussianReal]
  simp [neg_div]

private theorem char_pair (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (std.prod std) L =
      Complex.exp (((-((L (1,0))^2 + (L (0,1))^2) / 2 : ℝ)) : ℂ) := by
  rw [charFunDual_prod, char_one, char_one, ← Complex.exp_add]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  congr 1
  ring

theorem rotate (a b : ℝ) (h : a^2+b^2=1) :
    MeasurePreserving (fun z : ℝ × ℝ => (a*z.1+b*z.2, b*z.1-a*z.2))
      (std.prod std) (std.prod std) := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  let R := (a • X + b • Y).prod (b • X - a • Y)
  refine ⟨by fun_prop, ?_⟩
  change (std.prod std).map R = _
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map, char_pair, char_pair]
  have h1 : R (1,0) = a • ((1,0) : ℝ × ℝ) + b • ((0,1) : ℝ × ℝ) := by
    simp [R,X,Y,Prod.smul_mk]
  have h2 : R (0,1) = b • ((1,0) : ℝ × ℝ) - a • ((0,1) : ℝ × ℝ) := by
    simp [R,X,Y,Prod.smul_mk]
  simp only [ContinuousLinearMap.comp_apply, h1, h2, map_add, map_sub, map_smul,
    smul_eq_mul]
  have he (u v : ℝ) : (a*u+b*v)^2 + (b*u-a*v)^2 = u^2+v^2 := by
    calc
      _ = (a^2+b^2)*(u^2+v^2) := by ring
      _ = _ := by rw [h, one_mul]
  rw [he]

theorem mix_std (a b : ℝ) (h : a^2+b^2=1) :
    MeasurePreserving (fun z : ℝ × ℝ => a*z.1+b*z.2) (std.prod std) std :=
  measurePreserving_fst.comp (rotate a b h)

end EntropyIncrements.Gauss
