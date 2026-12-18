import ConditionalPowers.DirectionalIBP

/-! The exact Fourier coefficient bound in outer frequency L² uses
only directional energies on the fixed parameter cutoff support. -/
noncomputable section
namespace ConditionalPowers.DirectionalCoefficientEnergy
open MeasureTheory Set SpatialBand DirectionalIBP
open scoped FourierTransform ENNReal
variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [MeasurableSpace Z]

theorem integral_sq_inside (g : SchwartzMap W ℂ) (S : Set W)
    (hg : ∀ x∉S, g x=0) :
    ENNReal.ofReal ((∫ x, ‖g x‖)^2) ≤
      (∫⁻ x in S, ‖g x‖ₑ^2) * volume S := by
  have he : (∫ x : W, ‖g x‖) = ∫ x in S, ‖g x‖ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hg x hx])).symm
  rw [he,ENNReal.ofReal_pow (integral_nonneg fun _ => norm_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (g.integrable.norm.integrableOn)
      (Filter.Eventually.of_forall (fun x => norm_nonneg (g x)))]
  simp_rw [ofReal_norm_eq_enorm]
  have h := cs_integral ((volume : Measure W).restrict S) (fun x => ‖g x‖ₑ)
    g.continuous.measurable.enorm.aemeasurable
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
  have hp := ENNReal.pow_le_pow_left (n:=2) h
  have he' (D : ℝ≥0∞) : (D^(1/2:ℝ))^(2:ℕ)=D := by
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  exact hp.trans_eq (he' _)

theorem coefficient_energy_directional (ν : Measure Z) (G : Z→SchwartzMap W ℂ)
    (w : W) (n : ℕ) (S : Set W) (hSf : volume S<∞)
    (hg : ∀ z x, x∉S → G z x=0)
    (hd : ∀ z x, x∉S → repeated (‖w‖⁻¹ • w) n (G z) x=0)
    (hm₀ : AEMeasurable (fun z => ∫⁻ x in S,‖G z x‖ₑ^2) ν)
    (A B : ℝ≥0∞)
    (hA : (∫⁻ z, ∫⁻ x in S, ‖G z x‖ₑ^2 ∂volume ∂ν)≤A)
    (hB : (∫⁻ z, ∫⁻ x in S, ‖repeated (‖w‖⁻¹ • w) n (G z) x‖ₑ^2 ∂volume ∂ν)≤B) :
    (∫⁻ z, ENNReal.ofReal (‖𝓕 (G z : W→ℂ) w‖^2) ∂ν) ≤
      ENNReal.ofReal (2*((2:ℝ)^n/(1+‖w‖)^n)^2)*volume S*(A+B) := by
  let m := ‖w‖⁻¹ • w
  let D : ℝ := (2:ℝ)^n/(1+‖w‖)^n
  let K := ENNReal.ofReal (2*D^2)*volume S
  let E₀ (z : Z) : ℝ≥0∞ := ∫⁻ x in S,‖G z x‖ₑ^2
  let E₁ (z : Z) : ℝ≥0∞ := ∫⁻ x in S,‖repeated m n (G z) x‖ₑ^2
  have hK (z : Z) : ENNReal.ofReal (‖𝓕 (G z : W→ℂ) w‖^2) ≤ K*(E₀ z+E₁ z) := by
    let a := ∫ u : W, ‖G z u‖
    let b := ∫ u : W, ‖repeated m n (G z) u‖
    have ha : 0≤a := integral_nonneg fun _ => norm_nonneg _
    have hb : 0≤b := integral_nonneg fun _ => norm_nonneg _
    have h := directional_coefficient_bound (G z) w n
    have hh : ‖𝓕 (G z : W→ℂ) w‖^2 ≤ (2*D^2)*(a^2+b^2) :=
      (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
        change (D*(a+b))^2≤ (2*D^2)*(a^2+b^2)
        nlinarith only [mul_nonneg (sq_nonneg D) (sq_nonneg (a-b))])
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    rw [ENNReal.ofReal_mul (by positivity : 0≤2*D^2),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    dsimp only [K]
    rw [mul_assoc,show volume S*(E₀ z+E₁ z)=E₀ z*volume S+E₁ z*volume S from by
      rw [mul_comm,add_mul]]
    gcongr
    · exact integral_sq_inside (G z) S (hg z)
    · exact integral_sq_inside (repeated m n (G z)) S (hd z)
  calc
    _ ≤ ∫⁻ z, K*(E₀ z+E₁ z) ∂ν := lintegral_mono hK
    _ = K*((∫⁻ z, E₀ z ∂ν)+(∫⁻ z,E₁ z ∂ν)) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSf.ne),
        lintegral_add_left' hm₀]
    _ ≤ _ := mul_le_mul_right (add_le_add hA hB) _

end ConditionalPowers.DirectionalCoefficientEnergy
