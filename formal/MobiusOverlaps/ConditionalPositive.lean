import MobiusOverlaps.Exterior
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Strict positivity of the actual conditional probability given
all exterior symbols. For a finite alphabet a single conull set
works for every length, integer starting position and spelling. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace MobiusOverlaps.Cuts

theorem conditional_positive {X : Type*} [m₀ : MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {m : MeasurableSpace X} (hm : m ≤ m₀)
    {B : Set X} (hb : MeasurableSet[m₀] B)
    (null : ∀ S : Set X, MeasurableSet[m] S → μ (S ∩ B) = 0 → μ S = 0) :
    ∀ᵐ x ∂μ, 0 < (μ[B.indicator (fun _ => (1:ℝ)) | m]) x := by
  let f := B.indicator (fun _ => (1:ℝ))
  let z := μ[f | m]
  let S := {x | z x = 0}
  have sm : MeasurableSet[m] S := by
    have h : Measurable[m] z := stronglyMeasurable_condExp.measurable
    exact h (measurableSet_singleton 0)
  have e : (∫ x in S, z x ∂μ) = 0 := by
    rw [setIntegral_congr_fun (hm S sm) (g := fun _ => (0:ℝ))
      (show EqOn z (fun _ => 0) S from fun _ h => h)]
    simp
  have a := setIntegral_condExp (μ := μ) hm ((integrable_const (μ := μ) (1:ℝ)).indicator hb) sm
  rw [setIntegral_indicator hb,setIntegral_const,smul_eq_mul,mul_one] at a
  have b : μ.real (S ∩ B) = 0 := a.symm.trans e
  have c := null S sm ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp b)
  have ne : ∀ᵐ x ∂μ, z x ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using c
  have nonneg : 0 ≤ᵐ[μ] f := ae_of_all _ fun x => by
    by_cases h : x ∈ B <;> simp [f,h]
  have nn : 0 ≤ᵐ[μ] z := condExp_nonneg nonneg
  filter_upwards [nn,ne] with x h k
  exact lt_of_le_of_ne h (Ne.symm k)

namespace Process

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)

def posterior {a : ℕ} (b : ℤ) (v : Word A a) :=
  p.law[(occurrence b v).indicator (fun _ => (1:ℝ)) | exteriorSigma A b a]

theorem posterior_pos [Countable A] {a : ℕ} {b : ℤ} {v : Word A a}
    (hv : p.law (occurrence b v) ≠ 0) :
    ∀ᵐ x ∂p.law, 0 < p.posterior b v x :=
  conditional_positive (exterior_le b a) (measurable_occurrence b v)
    (fun _ hs => p.outside_null hv hs)

theorem finite_energy [Finite A] (hp : p.Positive) :
    ∀ᵐ x ∂p.law, ∀ b : ℤ, ∀ a : ℕ, ∀ v : Word A a, 0 < p.posterior b v x := by
  exact ae_all_iff.mpr fun b => ae_all_iff.mpr fun a => ae_all_iff.mpr fun v =>
    p.posterior_pos (p.occurrence_pos hp b v)

end Process
end MobiusOverlaps.Cuts
