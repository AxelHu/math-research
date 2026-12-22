import CutOverlaps.GroupGainPrefix
import CutOverlaps.StepSeparate
import Mathlib.MeasureTheory.Integral.Prod

/-! Pass from a uniform response gap for individual shifts to the
same gap between two conditional laws of the noisy observation. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps.Step
open GroupGain.Prefix

section Average
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {S T : Set Ω} {g : Ω → ℝ} {γ : ℝ}

theorem mean_gap (it : Integrable g ν) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (ps : 0 < ν.real S) (pt : 0 < ν.real T)
    (diff : ∀ v ∈ S, ∀ w ∈ T, γ ≤ g w - g v) :
    γ ≤ mean ν T g - mean ν S g := by
  have one (w : Ω) (hw : w ∈ T) : mean ν S g ≤ g w - γ := by
    rw [mean,div_le_iff₀ ps,mul_comm]
    have h := setIntegral_mono_on it.integrableOn
      (integrable_const (g w-γ)).integrableOn hs (fun v hv => by linarith only [diff v hv w hw])
    rwa [setIntegral_const,smul_eq_mul] at h
  rw [le_sub_iff_add_le]
  conv_rhs => unfold mean
  rw [le_div_iff₀ pt,mul_comm]
  have h := setIntegral_mono_on (integrable_const (γ + mean ν S g)).integrableOn it.integrableOn
    ht (fun w hw => by linarith only [one w hw])
  rwa [setIntegral_const,smul_eq_mul] at h

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

theorem mean_product {f : Y × Ω → ℝ} (it : Integrable f (μ.prod ν)) (S : Set Ω) :
    mean (μ.prod ν) (univ ×ˢ S) f = mean ν S (fun w => ∫ y, f (y,w) ∂μ) := by
  have h : (μ.prod ν).restrict (univ ×ˢ S) = μ.prod (ν.restrict S) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hi : Integrable f (μ.prod (ν.restrict S)) := h ▸
    (show Integrable f ((μ.prod ν).restrict (univ ×ˢ S)) from it.integrableOn)
  rw [mean,mean,measureReal_prod_prod,probReal_univ,one_mul,h,integral_prod_symm f hi]

end Average

variable {A Y : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y] {b : ℕ}

def sample (x : Y → ℤ) (s : Word A b → ℤ) (f : ℤ → ℝ) (t : Y × Path A) :=
  f (x t.1 + s (block 0 b t.2))

theorem sample_known (x : Y → ℤ) (s : Word A b → ℤ) (f : ℤ → ℝ) :
    (O x s).Known (sample x s f) :=
  fun z t ht => congrArg f ((O_at x s z t).mp ht)

variable (p : Process A) (μ : Measure Y) [IsProbabilityMeasure μ] (x : Y → ℤ)
    (s : Word A b → ℤ) (f : ℤ → ℝ) {γ : ℝ} {S T : Set (Path A)}

theorem sample_gap (hs : MeasurableSet S) (ht : MeasurableSet T)
    (ps : 0 < p.law.real S) (pt : 0 < p.law.real T)
    (gap : ∀ v ∈ S, ∀ w ∈ T,
      γ ≤ response μ x f (s (block 0 b w)) - response μ x f (s (block 0 b v))) :
    γ ≤ mean (μ.prod p.law) (univ ×ˢ T) (sample x s f) -
          mean (μ.prod p.law) (univ ×ˢ S) (sample x s f) := by
  have it := (sample_known x s f).integrable (μ.prod p.law)
  rw [mean_product it,mean_product it]
  exact mean_gap it.integral_prod_right hs ht ps pt gap

end CutOverlaps.Step
