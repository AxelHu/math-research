import CommonStates.Support
import CommonStates.Sharp

/-!
# Equality as a statement about the laws

On each positive matching cell the two laws, after conditioning, coincide.
Conversely this cellwise factorization constructs the sharp density.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Experiment

variable (e : Experiment Ω S)

/-- Equality of the two normalized restrictions, with denominators cleared. -/
def sameConditional (s : S) : Prop :=
  ∀ A : Set Ω, MeasurableSet A → e.q.real (A ∩ e.cell s) = e.mass s * e.p.real (A ∩ e.cell s)

variable [MeasurableSingletonClass S]

theorem integral_diagonal_on (J : Finset S) (A : Set Ω) :
    (∫ x in A, e.diagonal J x ∂e.q) =
      ∑ s ∈ J, e.q.real (A ∩ e.cell s) * (e.mass s)⁻¹ := by
  have hi : ∀ s ∈ J, Integrable ((e.cell s).indicator (fun _ => (e.mass s)⁻¹)) (e.q.restrict A) :=
    fun s _ => (integrable_const _).indicator (e.measurable_cell s)
  unfold diagonal
  rw [integral_finset_sum J hi]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [setIntegral_indicator (e.measurable_cell s), setIntegral_const, smul_eq_mul]

def splitDensity (J : Finset S) (hcover : ∀ᵐ x ∂e.p, e.left x ∈ J)
    (hJ : ∀ s ∈ J, 0 < e.mass s) (hc : ∀ s ∈ J, e.sameConditional s) : Density e where
  h := e.diagonal J
  nonneg := Eventually.of_forall (e.diagonal_nonneg J)
  integrable := e.integrable_test e.q J id
  represent A hA := by
    rw [e.integral_diagonal_on, ← e.split_by_cells J hcover A]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hc s hs A hA, mul_comm (e.mass s), mul_assoc, mul_inv_cancel₀ (hJ s hs).ne', mul_one]

theorem diagonal_memLp_two (J : Finset S) : MemLp (e.diagonal J) 2 e.q :=
  (memLp_two_iff_integrable_sq (e.integrable_test e.q J id).aestronglyMeasurable).mpr
    (e.integrable_test e.q J (fun z => z ^ 2))

theorem split_energy (J : Finset S) (hcover : ∀ᵐ x ∂e.p, e.left x ∈ J)
    (hJ : ∀ s ∈ J, 0 < e.mass s) (hc : ∀ s ∈ J, e.sameConditional s) :
    (e.splitDensity J hcover hJ hc).energy = J.card :=
  ((e.splitDensity J hcover hJ hc).energy_eq_card_iff (e.diagonal_memLp_two J) J hJ).mpr
    (EventuallyEq.refl _ _)

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e) [MeasurableSingletonClass S]

theorem conditional_of_equality (h2 : MemLp d.h 2 e.q)
    (heq : d.energy = e.positive.ncard) {s : S} (hs : 0 < e.mass s) :
    e.sameConditional s := by
  classical
  intro A hA
  have hm := hA.inter (e.measurable_cell s)
  have hh : d.h =ᵐ[e.q.restrict (A ∩ e.cell s)] (fun _ => (e.mass s)⁻¹) := by
    filter_upwards [ae_restrict_of_ae ((d.energy_eq_ncard_iff h2).mp heq),
      ae_restrict_mem hm] with x hx hxs
    obtain ⟨hl, hr⟩ := e.mem_cell.mp hxs.2
    rw [hx]
    unfold Experiment.fullDiagonal
    simp [hl, hr]
  rw [← d.represent _ hm, integral_congr_ae hh, setIntegral_const, smul_eq_mul]
  field_simp

end Density

namespace Density

variable {e : Experiment Ω S} (d : Density e) [MeasurableEq S]

theorem energy_eq_iff_conditionals (h2 : MemLp d.h 2 e.q) :
    d.energy = e.positive.ncard ↔ ∀ s ∈ e.positive, e.sameConditional s := by
  refine ⟨fun heq _ hs => d.conditional_of_equality h2 heq hs, ?_⟩
  intro hc
  have hf := d.finite_positive h2
  have hcover : ∀ᵐ x ∂e.p, e.left x ∈ hf.toFinset :=
    (e.ae_positive d.ac).mono fun _ hx => hf.mem_toFinset.mpr hx
  have hJ : ∀ s ∈ hf.toFinset, 0 < e.mass s := fun _ hs => hf.mem_toFinset.mp hs
  let other := e.splitDensity hf.toFinset hcover hJ (fun s hs => hc s (hJ s hs))
  rw [d.energy_eq_ncard_iff h2, ← e.diagonal_all hf.toFinset hf.coe_toFinset]
  exact d.unique other

end Density

end CommonStates
