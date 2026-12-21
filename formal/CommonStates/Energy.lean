import CommonStates.Cells

/-!
# The exact quadratic deficit

The deficit for every finite selection is the squared distance to its
diagonal density. Finiteness and the equality characterization follow
without assuming in advance that the positive states are countable.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Experiment

variable (e : Experiment Ω S)

/-- Reciprocal state mass on the diagonal and zero off it. The convention
    for a state of zero mass is automatic since the inverse of zero is zero. -/
def fullDiagonal (x : Ω) : ℝ := by
  classical
  exact if e.left x = e.right x then (e.mass (e.left x))⁻¹ else 0

theorem diagonal_all (J : Finset S) (hJ : (J : Set S) = e.positive) :
    e.diagonal J = e.fullDiagonal := by
  classical
  funext x
  unfold fullDiagonal
  by_cases hx : e.left x = e.right x
  · rw [if_pos hx]
    by_cases hs : e.left x ∈ J
    · exact e.diagonal_of_mem J hs (e.mem_cell.mpr ⟨rfl, hx.symm⟩)
    · have hm : e.mass (e.left x) = 0 := by
        apply le_antisymm _ (e.mass_nonneg _)
        exact le_of_not_gt fun h => hs (show e.left x ∈ (J : Set S) by rw [hJ]; exact h)
      rw [hm, inv_zero]
      exact e.diagonal_of_outside J fun s hs' h => hs ((e.mem_cell.mp h).1.symm ▸ hs')
  · rw [if_neg hx]
    refine e.diagonal_of_outside J ?_
    intro s _ h
    exact hx ((e.mem_cell.mp h).1.trans (e.mem_cell.mp h).2.symm)

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e) [MeasurableSingletonClass S]

theorem integrable_residual (h2 : MemLp d.h 2 e.q) (J : Finset S) :
    Integrable (fun x => (d.h x - e.diagonal J x) ^ 2) e.q := by
  simp_rw [d.residual_expansion]
  exact h2.integrable_sq.sub (integrable_finset_sum J (fun s _ => d.integrable_charge s))

theorem residual_integral (h2 : MemLp d.h 2 e.q) (J : Finset S)
    (hJ : ∀ s ∈ J, 0 < e.mass s) :
    (∫ x, (d.h x - e.diagonal J x) ^ 2 ∂e.q) = d.energy - (J.card : ℝ) := by
  simp_rw [d.residual_expansion]
  rw [integral_sub h2.integrable_sq (integrable_finset_sum J (fun s _ => d.integrable_charge s)),
    integral_finset_sum J (fun s _ => d.integrable_charge s)]
  unfold energy
  congr 1
  calc
    _ = ∑ _s ∈ J, (1 : ℝ) := Finset.sum_congr rfl (fun s hs => d.integral_charge s (hJ s hs))
    _ = _ := by simp

theorem card_le_energy (h2 : MemLp d.h 2 e.q) (J : Finset S)
    (hJ : ∀ s ∈ J, 0 < e.mass s) : (J.card : ℝ) ≤ d.energy := by
  apply sub_nonneg.mp
  rw [← d.residual_integral h2 J hJ]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem energy_eq_card_iff (h2 : MemLp d.h 2 e.q) (J : Finset S)
    (hJ : ∀ s ∈ J, 0 < e.mass s) :
    d.energy = (J.card : ℝ) ↔ d.h =ᵐ[e.q] e.diagonal J := by
  rw [← sub_eq_zero, ← d.residual_integral h2 J hJ,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (d.integrable_residual h2 J)]
  constructor
  · intro hz
    filter_upwards [hz] with x hx
    change (d.h x - e.diagonal J x) ^ 2 = 0 at hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  · intro he
    filter_upwards [he] with x hx
    change (d.h x - e.diagonal J x) ^ 2 = 0
    simp [hx]

theorem finite_positive (h2 : MemLp d.h 2 e.q) : e.positive.Finite := by
  by_contra h
  obtain ⟨J, hJ, hcard⟩ :=
    (show e.positive.Infinite from h).exists_subset_card_eq (⌊d.energy⌋₊ + 1)
  have hc := Nat.le_floor (d.card_le_energy h2 J (fun _ hs => hJ hs))
  rw [hcard] at hc
  exact Nat.not_succ_le_self _ hc

theorem ncard_le_energy (h2 : MemLp d.h 2 e.q) :
    (e.positive.ncard : ℝ) ≤ d.energy := by
  have hf := d.finite_positive h2
  rw [Set.ncard_eq_toFinset_card e.positive hf]
  exact d.card_le_energy h2 hf.toFinset (fun _ hs => hf.mem_toFinset.mp hs)

theorem energy_eq_ncard_iff (h2 : MemLp d.h 2 e.q) :
    d.energy = (e.positive.ncard : ℝ) ↔ d.h =ᵐ[e.q] e.fullDiagonal := by
  have hf := d.finite_positive h2
  rw [Set.ncard_eq_toFinset_card e.positive hf,
    d.energy_eq_card_iff h2 hf.toFinset (fun _ hs => hf.mem_toFinset.mp hs),
    e.diagonal_all hf.toFinset hf.coe_toFinset]

end Density

end CommonStates
