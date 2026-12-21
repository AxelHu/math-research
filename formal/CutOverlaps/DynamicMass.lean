import CutOverlaps.DynamicHistory

/-! Conditional probability on a test set of the past.  The last
identity is the factorization for two independent halves. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset

section
variable {Ω : Type*} {G : MeasurableSpace Ω} [M : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (le : G ≤ M) {S U : Set Ω}
    (known : MeasurableSet[G] S) (meas : MeasurableSet U) {d : ℝ}
include le known meas

theorem post_mass : (∫ x in S, posterior G μ U x ∂μ) = μ.real (S ∩ U) := by
  unfold posterior
  rw [setIntegral_condExp le ((integrable_const (1:ℝ)).indicator meas) known,
    setIntegral_indicator meas,setIntegral_const,smul_eq_mul,mul_one]

theorem post_upper (hi : ∀ x ∈ S, posterior G μ U x ≤ d) :
    μ.real (S ∩ U) ≤ d * μ.real S := by
  rw [←post_mass μ le known meas]
  refine (integral_mono_ae integrable_condExp.integrableOn (integrable_const d)
    (show posterior G μ U ≤ᵐ[μ.restrict S] fun _ => d from ?_)).trans_eq ?_
  · filter_upwards [ae_restrict_mem (le _ known)] with x hx
    exact hi x hx
  rw [setIntegral_const,smul_eq_mul,mul_comm]

theorem post_lower (lo : ∀ᵐ x ∂μ, x ∈ S → d ≤ posterior G μ U x) :
    d * μ.real S ≤ μ.real (S ∩ U) := by
  rw [←post_mass μ le known meas]
  refine le_trans (le_of_eq ?_) (integral_mono_ae (integrable_const d)
    integrable_condExp.integrableOn
    (show (fun _ => d) ≤ᵐ[μ.restrict S] posterior G μ U from ?_))
  · rw [setIntegral_const,smul_eq_mul,mul_comm]
  filter_upwards [ae_restrict_mem (le _ known),ae_restrict_of_ae lo] with x hx e
  exact e hx

end

variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}

theorem independent {S : Set (Path A)} (known : MeasurableSet[history A 0] S)
    (W : Word A a → Prop) :
    (joint p.law 0).real (S ∩ prefixEvent W) =
      p.law.real S * p.law.real (prefixEvent W) := by
  have eq : splice 0 ⁻¹' (S ∩ prefixEvent W) = S ×ˢ prefixEvent W := by
    ext ⟨x,y⟩
    simp only [Set.mem_preimage,Set.mem_inter_iff,Set.mem_prod,splice_history known,
      prefixEvent,Set.mem_setOf_eq,
      show block 0 a (splice 0 (x,y)) = block 0 a y by
        simpa only [Nat.cast_zero] using after_splice 0 a x y]
  rw [measureReal_def,joint,Measure.map_apply (measurable_splice _)
    ((sub A 0 _ known).inter (prefix_measurable W)),eq,←measureReal_def,measureReal_prod_prod]

omit [MeasurableSingletonClass A] [Fintype A] in
theorem shift_mass (i : ℤ) {S : Set (Path A)} (m : MeasurableSet S) :
    p.law.real (shift i ⁻¹' S) = p.law.real S := by
  rw [measureReal_def,←Measure.map_apply (measurable_shift i) m,p.stationary i]
  rfl

end CutOverlaps.Dictionary.Past.Dynamic
