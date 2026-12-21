import CircleLists.Ordered.Amplitude
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Matrix integration with a finite pin set and an arbitrary underlying measure. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def finiteEntries (μ : Measure Ω) (A : Ω → Matrix Z W ℂ) :=
  ∀ z w, Integrable (fun ω => A ω z w) μ

def avg (μ : Measure Ω) (A : Ω → Matrix Z W ℂ) :=
  Matrix.of fun z w => ∫ ω, A ω z w ∂μ

theorem avg_apply (μ : Measure Ω) (A : Ω → Matrix Z W ℂ) (z : Z) (w : W) :
    avg μ A z w = ∫ ω, A ω z w ∂μ := rfl

theorem avg_sub {A B : Ω → Matrix Z W ℂ}
    (ha : finiteEntries μ A) (hb : finiteEntries μ B) :
    avg μ (fun ω => A ω - B ω) = avg μ A - avg μ B := by
  ext z w
  simp only [avg_apply,Matrix.sub_apply]
  exact integral_sub (ha z w) (hb z w)

theorem avg_self {A : Ω → Matrix Z Z ℂ} (μ : Measure Ω)
    (ha : ∀ ω, (A ω).IsHermitian) : (avg μ A).IsHermitian := by
  ext z y
  rw [Matrix.conjTranspose_apply,avg_apply,Complex.star_def,avg_apply]
  erw [←integral_conj (f:=fun ω => A ω y z)]
  apply integral_congr_ae
  exact ae_of_all _ (fun ω => (ha ω).apply z y)

variable [Fintype Z]

theorem avg_form {A : Ω → Matrix Z Z ℂ} (ha : finiteEntries μ A) (x : Z → ℂ) :
    star x ⬝ᵥ (avg μ A *ᵥ x) = ∫ ω, star x ⬝ᵥ (A ω *ᵥ x) ∂μ := by
  let term (z y : Z) (ω : Ω) := star (x z) * (A ω z y * x y)
  have hh (z y : Z) : Integrable (term z y) μ :=
    ((ha z y).mul_const (x y)).const_mul (star (x z))
  have row (z : Z) : Integrable (fun ω => ∑ y, term z y ω) μ :=
    integrable_finset_sum _ (fun y _ => hh z y)
  simp only [dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,avg_apply]
  rw [integral_finset_sum univ (fun z _ => row z)]
  apply sum_congr rfl
  intro z _
  rw [integral_finset_sum univ (fun y _ => hh z y)]
  apply sum_congr rfl
  intro y _
  unfold term
  erw [integral_const_mul,integral_mul_const]
  rfl

theorem avg_psd {A : Ω → Matrix Z Z ℂ} (ha : finiteEntries μ A)
    (h : ∀ ω, (A ω).PosSemidef) : (avg μ A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (avg_self μ (fun ω => (h ω).isHermitian))
  intro x
  rw [avg_form ha]
  exact integral_nonneg (fun ω => (h ω).dotProduct_mulVec_nonneg x)

theorem avg_mono {A B : Ω → Matrix Z Z ℂ}
    (ha : finiteEntries μ A) (hb : finiteEntries μ B) (h : ∀ ω, A ω ≤ B ω) :
    avg μ A ≤ avg μ B := by
  rw [Matrix.le_iff,←avg_sub hb ha]
  exact avg_psd (fun z y => (hb z y).sub (ha z y)) (fun ω => Matrix.le_iff.mp (h ω))

end Average

end CircleLists.Ordered
