import CircleLists.Ordered.IntegralOrder

/-! The affine minorant of a rank-one Gram matrix under arbitrary probability averages. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem conj_int {f : Ω → ℂ} (h : Integrable f μ) :
    Integrable (fun ω => conj (f ω)) μ := by
  apply h.norm.mono'
  · exact Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable
  exact ae_of_all _ (fun ω => (RCLike.norm_conj (f ω)).le)

def square (x : Z → ℂ) := vecMulVec x (star x)

def tangent (m x : Z → ℂ) :=
  Matrix.of fun z y => x z * conj (m y) + m z * conj (x y) - m z * conj (m y)

theorem minorant [Fintype Z] (m x : Z → ℂ) : tangent m x ≤ square x := by
  rw [Matrix.le_iff]
  convert posSemidef_vecMulVec_self_star (x-m) using 1
  ext z y
  simp only [Matrix.sub_apply,square,vecMulVec_apply,Pi.star_apply,Pi.sub_apply,
    Complex.star_def,map_sub,tangent,Matrix.of_apply]
  ring

variable {u : Ω → Z → ℂ}
variable (hu : ∀ z, Integrable (fun ω => u ω z) μ)

include hu in
theorem tangent_entries [IsFiniteMeasure μ] (m : Z → ℂ) :
    finiteEntries μ (fun ω => tangent m (u ω)) := by
  intro z y
  exact (((hu z).mul_const _).add ((conj_int (hu y)).const_mul _)).sub (integrable_const _)

def mean (μ : Measure Ω) (u : Ω → Z → ℂ) (z : Z) := ∫ ω, u ω z ∂μ

include hu in
theorem tangent_identity [IsProbabilityMeasure μ] :
    avg μ (fun ω => tangent (mean μ u) (u ω)) = square (mean μ u) := by
  ext z y
  let m := mean μ u
  have h₁ := (hu z).mul_const (conj (m y))
  have h₂ := (conj_int (hu y)).const_mul (m z)
  rw [avg_apply]
  simp only [tangent,Matrix.of_apply,square,vecMulVec_apply,Pi.star_apply,Complex.star_def]
  erw [integral_sub (h₁.add h₂) (integrable_const _),integral_add h₁ h₂]
  erw [integral_mul_const,integral_const_mul,integral_conj,integral_const]
  simp only [probReal_univ,one_smul]
  change m z * conj (m y) + m z * conj (m y) - m z * conj (m y) = m z * conj (m y)
  abel

include hu in
theorem jensen [IsProbabilityMeasure μ] [Fintype Z] {K : Ω → Matrix Z Z ℂ}
    (hk : finiteEntries μ K) (h : ∀ ω, square (u ω) ≤ K ω) :
    square (mean μ u) ≤ avg μ K := by
  rw [←tangent_identity hu]
  exact avg_mono (tangent_entries hu _) hk (fun ω => (minorant _ _).trans (h ω))

end Average

end CircleLists.Ordered
