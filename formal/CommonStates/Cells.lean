import CommonStates.Basic

/-!
# Finite sums on matching cells

At most one matching-cell indicator is nonzero at each sample. This gives
a pointwise expansion of the squared residual with no cross terms.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]

namespace Experiment

variable (e : Experiment Ω S)

theorem sum_cells_of_mem (J : Finset S) (g : S → Ω → ℝ)
    {x : Ω} {s : S} (hs : s ∈ J) (hx : x ∈ e.cell s) :
    ∑ t ∈ J, (e.cell t).indicator (g t) x = g s x := by
  classical
  rw [Finset.sum_eq_single_of_mem s hs]
  · exact Set.indicator_of_mem hx _
  · intro t _ hts
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (e.cell_disjoint hts) · hx) _

theorem sum_cells_of_outside (J : Finset S) (g : S → Ω → ℝ)
    {x : Ω} (hx : ∀ s ∈ J, x ∉ e.cell s) :
    ∑ t ∈ J, (e.cell t).indicator (g t) x = 0 :=
  Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (hx t ht) _

theorem diagonal_of_mem (J : Finset S) {s : S} {x : Ω}
    (hs : s ∈ J) (hx : x ∈ e.cell s) :
    e.diagonal J x = (e.mass s)⁻¹ :=
  e.sum_cells_of_mem J (fun t _ => (e.mass t)⁻¹) hs hx

theorem diagonal_of_outside (J : Finset S) {x : Ω}
    (hx : ∀ s ∈ J, x ∉ e.cell s) : e.diagonal J x = 0 :=
  e.sum_cells_of_outside J (fun t _ => (e.mass t)⁻¹) hx

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e)

def deduction (s : S) (x : Ω) : ℝ :=
  2 * (e.mass s)⁻¹ * d.h x - ((e.mass s)⁻¹) ^ 2

def charge (s : S) : Ω → ℝ := (e.cell s).indicator (d.deduction s)

theorem residual_expansion (J : Finset S) (x : Ω) :
    (d.h x - e.diagonal J x) ^ 2 = d.h x ^ 2 - ∑ s ∈ J, d.charge s x := by
  by_cases hx : ∃ s ∈ J, x ∈ e.cell s
  · obtain ⟨s, hs, hxs⟩ := hx
    unfold charge
    rw [e.diagonal_of_mem J hs hxs, e.sum_cells_of_mem J d.deduction hs hxs]
    unfold deduction
    ring
  · have hout : ∀ s ∈ J, x ∉ e.cell s := fun s hs hxs => hx ⟨s, hs, hxs⟩
    unfold charge
    rw [e.diagonal_of_outside J hout, e.sum_cells_of_outside J d.deduction hout]
    simp

variable [MeasurableSingletonClass S]

theorem integrable_charge (s : S) : Integrable (d.charge s) e.q := by
  exact ((d.integrable.const_mul (2 * (e.mass s)⁻¹)).sub
    (integrable_const (((e.mass s)⁻¹) ^ 2))).indicator (e.measurable_cell s)

theorem integral_charge (s : S) (hs : 0 < e.mass s) :
    (∫ x, d.charge s x ∂e.q) = 1 := by
  unfold charge
  rw [integral_indicator (e.measurable_cell s)]
  unfold deduction
  rw [integral_sub ((d.integrable.const_mul _).integrableOn) (integrable_const _),
    integral_const_mul, d.cell_integral s, setIntegral_const, smul_eq_mul, e.mass_cell_q]
  field_simp
  ring

end Density

end CommonStates
