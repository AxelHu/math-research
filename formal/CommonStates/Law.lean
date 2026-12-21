import CommonStates.Energy
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Native measure interfaces

Both an externally supplied real density and Mathlib's Radon--Nikodym
derivative yield the same state theorem. The proof only uses absolute
continuity in the direction from the joint law to the independent law.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Density

variable {e : Experiment Ω S} (d : Density e)

theorem withDensity_eq : e.q.withDensity (fun x => ENNReal.ofReal (d.h x)) = e.p := by
  refine Measure.ext fun A hA => ?_
  have hn : 0 ≤ᶠ[ae (e.q.restrict A)] d.h := ae_restrict_of_ae d.nonneg
  rw [withDensity_apply _ hA,
    ← ofReal_integral_eq_lintegral_ofReal d.integrable.integrableOn hn,
    d.represent A hA, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

include d in
theorem ac : e.p ≪ e.q := by
  rw [← d.withDensity_eq]
  exact withDensity_absolutelyContinuous _ _

theorem unique (d' : Density e) : d.h =ᵐ[e.q] d'.h :=
  d.integrable.ae_eq_of_forall_setIntegral_eq _ _ d'.integrable fun A hA _ =>
    (d.represent A hA).trans (d'.represent A hA).symm

end Density

namespace Experiment

variable (e : Experiment Ω S)

def ofWithDensity {h : Ω → ℝ} (hi : Integrable h e.q) (h0 : ∀ᵐ x ∂e.q, 0 ≤ h x)
    (hp : e.p = e.q.withDensity (fun x => ENNReal.ofReal (h x))) : Density e where
  h := h
  nonneg := h0
  integrable := hi
  represent := by
    intro A hA
    have hn : 0 ≤ᶠ[ae (e.q.restrict A)] h := ae_restrict_of_ae h0
    rw [measureReal_def, hp, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn hn,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]

def rn (hp : e.p ≪ e.q) : Density e where
  h x := (e.p.rnDeriv e.q x).toReal
  integrable := Measure.integrable_toReal_rnDeriv
  nonneg := Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  represent A _ := Measure.setIntegral_toReal_rnDeriv hp A

variable [MeasurableSingletonClass S]

theorem state_count_withDensity {h : Ω → ℝ}
    (hp : e.p = e.q.withDensity (fun x => ENNReal.ofReal (h x)))
    (h0 : ∀ᵐ x ∂e.q, 0 ≤ h x) (h2 : MemLp h 2 e.q) :
    e.positive.Finite ∧
      (e.positive.ncard : ℝ) ≤ ∫ x, h x ^ 2 ∂e.q ∧
      ((∫ x, h x ^ 2 ∂e.q) = (e.positive.ncard : ℝ) ↔ h =ᵐ[e.q] e.fullDiagonal) := by
  let d := e.ofWithDensity (h2.integrable (by norm_num)) h0 hp
  exact ⟨d.finite_positive h2, d.ncard_le_energy h2, d.energy_eq_ncard_iff h2⟩

theorem state_count_rnDeriv (hp : e.p ≪ e.q)
    (h2 : MemLp (fun x => (e.p.rnDeriv e.q x).toReal) 2 e.q) :
    e.positive.Finite ∧
      (e.positive.ncard : ℝ) ≤ ∫ x, (e.p.rnDeriv e.q x).toReal ^ 2 ∂e.q ∧
      ((∫ x, (e.p.rnDeriv e.q x).toReal ^ 2 ∂e.q) = (e.positive.ncard : ℝ) ↔
        (fun x => (e.p.rnDeriv e.q x).toReal) =ᵐ[e.q] e.fullDiagonal) :=
  ⟨(e.rn hp).finite_positive h2, (e.rn hp).ncard_le_energy h2,
    (e.rn hp).energy_eq_ncard_iff h2⟩

end Experiment

end CommonStates
