import Recovery.Application

/-! # Affine change of variables without normalisation -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Density

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {p J : ℝ}
    {e : X ≃ᵐ X} {f : X → ℝ≥0∞}

def carried (p J : ℝ) (e : X ≃ᵐ X) (f : X → ℝ≥0∞) (x : X) :=
  ENNReal.ofReal (p/J) * f (e.symm x)

lemma carried_meas (p J : ℝ) (e : X ≃ᵐ X) (hf : Measurable f) :
    Measurable (carried p J e f) :=
  measurable_const.mul (hf.comp e.symm.measurable)

lemma substitute (hp : 0 ≤ p)
    (hd : ν.map e = ENNReal.ofReal J⁻¹ • ν)
    (hf : Measurable f) {E : Set X} (he : MeasurableSet E) :
    (ν.withDensity (carried p J e f)) E =
      ENNReal.ofReal p * (ν.withDensity f) (e ⁻¹' E) := by
  have hh : Measurable (fun x ↦ f (e.symm x)) := hf.comp e.symm.measurable
  have hi := setLIntegral_map (μ := ν) he hh e.measurable
  rw [hd,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul] at hi
  simp only [MeasurableEquiv.symm_apply_apply] at hi
  rw [withDensity_apply _ he,withDensity_apply _ (e.measurable he)]
  unfold carried
  rw [lintegral_const_mul _ hh,div_eq_mul_inv,ENNReal.ofReal_mul hp,mul_assoc,hi]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

def affine (A : F →ₗ[ℝ] F) (ha : 0 < A.det) (b : F) : F ≃ᵐ F :=
  (A.equivOfDetNeZero ha.ne').toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.addRight b)

lemma affine_apply (A : F →ₗ[ℝ] F) (ha : 0 < A.det) (b x : F) :
    affine A ha b x = A x + b := rfl

lemma transport (A : F →ₗ[ℝ] F) (ha : 0 < A.det) (b : F) :
    μ.map (affine A ha b) = ENNReal.ofReal A.det⁻¹ • μ := by
  ext E he
  rw [Measure.map_apply (MeasurableEquiv.measurable _) he,Measure.smul_apply,smul_eq_mul]
  change μ (A ⁻¹' ((fun x ↦ x+b) ⁻¹' E)) = _
  rw [μ.addHaar_preimage_linearMap ha.ne',measure_preimage_add_right,abs_of_pos (inv_pos.mpr ha)]

end Density

section Preserve

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {J : ℝ}
    {e : X ≃ᵐ X} {p : X → Prop}

lemma backward (hj : 0 < J) (hd : ν.map e = ENNReal.ofReal J⁻¹ • ν)
    (h : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂ν, p (e.symm x) := by
  have hb := (MeasurableEquiv.quasiMeasurePreserving_symm ν e).ae h
  rw [hd] at hb
  exact (Measure.absolutelyContinuous_smul
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hj)).ne').ae_le hb

lemma forward_image (hd : ν.map e = ENNReal.ofReal J⁻¹ • ν)
    (h : ∀ᵐ x ∂ν, p x) : ∀ᵐ x ∂ν, p (e x) := by
  apply ae_of_ae_map e.measurable.aemeasurable
  rw [hd]
  rw [ae_iff,Measure.smul_apply,ae_iff.mp h,smul_zero]

end Preserve

section RealSum

variable {I X : Type*} [Fintype I] [MeasurableSpace X]
    {p J : I → ℝ} {e : I → X ≃ᵐ X}
    {f : I → X → ℝ≥0∞} {x : X} {a : ℝ≥0∞}

lemma from_ennreal (hp : ∀ i, 0 < p i) (hj : ∀ i, 0 < J i)
    (ha : a ≠ ∞) (he : a = ∑ i, carried (p i) (J i) (e i) (f i) x) :
    a.toReal = ∑ i, p i / J i * (f i ((e i).symm x)).toReal := by
  rw [he] at ha ⊢
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp ha)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [carried,ENNReal.toReal_mul,ENNReal.toReal_ofReal (div_pos (hp _) (hj _)).le]

end RealSum

end BranchLaw
end
