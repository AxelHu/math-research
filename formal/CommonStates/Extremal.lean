import CommonStates.Extended

/-!
# Boundedness and extremal densities

Equality in the second-moment bound forces essential boundedness, but
does not in general force equal masses. Equality in the essential-
supremum bound forces both the diagonal formula and equal masses.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

namespace CommonStates

universe u v

variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]


namespace Experiment

variable (e : Experiment Ω S)

theorem diagonal_le (J : Finset S) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ s ∈ J, (e.mass s)⁻¹ ≤ C) (x : Ω) : e.diagonal J x ≤ C := by
  by_cases hx : ∃ s ∈ J, x ∈ e.cell s
  · obtain ⟨s, hs, hx⟩ := hx
    rw [e.diagonal_of_mem J hs hx]
    exact hb s hs
  · rw [e.diagonal_of_outside J (fun s hs h => hx ⟨s, hs, h⟩)]
    exact hC

end Experiment

namespace Density

variable {e : Experiment Ω S} (d : Density e)

/-- The positive values of the density are all equal to the state count. -/
def saturated : Prop :=
  ∀ᵐ x ∂e.q, d.h x = 0 ∨ d.h x = (e.positive.ncard : ℝ)

theorem saturated_bound (hs : d.saturated) :
    ∀ᵐ x ∂e.q, ‖d.h x‖ ≤ (e.positive.ncard : ℝ) := by
  filter_upwards [hs] with x hx
  rcases hx with hx | hx
  · rw [hx, norm_zero]
    exact Nat.cast_nonneg _
  · rw [hx, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

theorem saturated_top (hs : d.saturated) : MemLp d.h ∞ e.q :=
  memLp_top_of_bound d.integrable.aestronglyMeasurable _ (d.saturated_bound hs)

theorem saturated_energy (hs : d.saturated) : d.energy = e.positive.ncard := by
  have hh : (fun x => d.h x ^ 2) =ᵐ[e.q] fun x => (e.positive.ncard : ℝ) * d.h x := by
    filter_upwards [hs] with x hx
    rcases hx with hx | hx <;> simp [hx, sq]
  unfold energy
  rw [integral_congr_ae hh, integral_const_mul, d.integral_one, mul_one]

variable [MeasurableSingletonClass S]

theorem inv_mass_le_of_bound {C : ℝ} (hb : ∀ᵐ x ∂e.q, d.h x ≤ C)
    {s : S} (hs : 0 < e.mass s) : (e.mass s)⁻¹ ≤ C := by
  have h : (∫ x in e.cell s, d.h x ∂e.q) ≤ ∫ _x in e.cell s, C ∂e.q :=
    integral_mono_ae d.integrable.integrableOn (integrable_const C) (ae_restrict_of_ae hb)
  rw [d.cell_integral, setIntegral_const, e.mass_cell_q, smul_eq_mul, sq, mul_assoc] at h
  exact (inv_le_iff_one_le_mul₀ hs).mpr ((mul_le_mul_iff_right₀ hs).mp (by simpa [mul_comm C] using h))

theorem bound_iff_of_energy_eq (h2 : MemLp d.h 2 e.q) (heq : d.energy = e.positive.ncard)
    {C : ℝ} (hC : 0 ≤ C) :
    (∀ᵐ x ∂e.q, d.h x ≤ C) ↔ ∀ s ∈ e.positive, (e.mass s)⁻¹ ≤ C := by
  refine ⟨fun hb _ hs => d.inv_mass_le_of_bound hb hs, ?_⟩
  intro hb
  have hf := d.finite_positive h2
  have hd := (d.energy_eq_ncard_iff h2).mp heq
  rw [← e.diagonal_all hf.toFinset hf.coe_toFinset] at hd
  filter_upwards [hd] with x hx
  rw [hx]
  exact e.diagonal_le hf.toFinset hC (fun s hs => hb s (hf.mem_toFinset.mp hs)) x

theorem memLp_top_of_energy_eq (h2 : MemLp d.h 2 e.q) (heq : d.energy = e.positive.ncard) :
    MemLp d.h ∞ e.q := by
  have hf := d.finite_positive h2
  let C := ∑ s ∈ hf.toFinset, (e.mass s)⁻¹
  have hnonneg : ∀ s ∈ hf.toFinset, 0 ≤ (e.mass s)⁻¹ :=
    fun s _ => inv_nonneg.mpr (e.mass_nonneg s)
  have hb := (d.bound_iff_of_energy_eq h2 heq (show 0 ≤ C from Finset.sum_nonneg hnonneg)).mpr
    (fun _ hs => Finset.single_le_sum hnonneg (hf.mem_toFinset.mpr hs))
  apply memLp_top_of_bound d.integrable.aestronglyMeasurable C
  filter_upwards [hb, d.nonneg] with x hx h0
  rwa [Real.norm_eq_abs, abs_of_nonneg h0]

theorem saturated_iff_diagonal_uniform (h2 : MemLp d.h 2 e.q) :
    d.saturated ↔ d.h =ᵐ[e.q] e.fullDiagonal ∧
      ∀ s ∈ e.positive, (e.mass s)⁻¹ = (e.positive.ncard : ℝ) := by
  classical
  constructor
  · intro hs
    have hd := (d.energy_eq_ncard_iff h2).mp (d.saturated_energy hs)
    refine ⟨hd, ?_⟩
    intro s hm
    have hpos : 0 < e.q.real (e.cell s) := by
      rw [e.mass_cell_q]
      exact sq_pos_of_pos hm
    haveI : (ae (e.q.restrict (e.cell s))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp hpos.ne'))
    obtain ⟨x, hcell, hx, hy⟩ :=
      ((ae_restrict_mem (μ := e.q) (e.measurable_cell s)).and
        (ae_restrict_of_ae (hd.and hs))).exists
    obtain ⟨hl, hr⟩ := e.mem_cell.mp hcell
    unfold Experiment.fullDiagonal at hx
    simp only [hl, hr, if_true] at hx
    rw [hx] at hy
    exact hy.resolve_left (inv_pos.mpr (show 0 < e.mass s from hm)).ne'
  · rintro ⟨hd, hm⟩
    have hf := d.finite_positive h2
    rw [← e.diagonal_all hf.toFinset hf.coe_toFinset] at hd
    filter_upwards [hd] with x hx
    rw [hx]
    by_cases hg : ∃ s ∈ hf.toFinset, x ∈ e.cell s
    · obtain ⟨s, hs, hxs⟩ := hg
      exact .inr ((e.diagonal_of_mem _ hs hxs).trans (hm _ (hf.mem_toFinset.mp hs)))
    · exact .inl (e.diagonal_of_outside _ (fun s h h' => hg ⟨s, h, h'⟩))

end Density

end CommonStates
