import SpectralSampling.Density

/-!
# Detecting zero displacements on the original probability space

No eigenfunction projection, conditional identity or invariant test is
a hypothesis of the resulting profile.
-/

namespace SpectralSampling.Waves
noncomputable section
open MeasureTheory Filter

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (s : Waves μ)

theorem defect_density (h : s.expands unitPhase) (r : ℕ) :
    ∀ᵐ x ∂μ, defect (s.weight x) s.phase r = (s.shifted r).density 2 x := by
  have hg := (s.shifted r).good_ae (displacement_square s.preserves.measurable r)
    (displacement_norm r) (s.shift_expands h r)
  filter_upwards [hg,s.shift_term r] with x hx ht
  unfold defect
  rw [← ((s.shifted r).density_sum hx).tsum_eq]
  exact tsum_congr (fun i => (ht i).symm)

theorem density_displacement (h : s.expands unitPhase) (r : ℕ) {B : Set ℝ}
    (hB : Stable μ B) :
    (∫ x in B, (s.shifted r).density 2 x ∂μ) = ∫ x in B, ‖displacement r x‖^2 ∂μ :=
  (s.shifted r).density_identity (displacement_square s.preserves.measurable r)
    (displacement_norm r) (s.shift_expands h r) hB

theorem row_coefficient (h : s.expands unitPhase) (r i : ℕ) :
    ∀ᵐ x ∂μ, ‖(s.shifted r).coeff i x‖ ≤ (s.shifted r).density 2 x := by
  let u := s.shifted r
  have ht : ∀ᵐ x ∂μ, ‖u.coeff i (twice x)‖ = ‖u.coeff i x‖ := by
    filter_upwards [u.eigen i] with x hx
    rw [hx, norm_mul, phase_norm, one_mul]
  refine stable_comparison (u.square i).meas.norm (u.density_meas 2)
    (u.square i).integrable.norm (u.density_int 2) ht (u.density_stable 2) ?_
  intro B hB
  refine (u.local_coefficient hB (displacement_square s.preserves.measurable r)
    (s.shift_expands h r) i).trans ?_
  exact (chord_reduction (hB.preserves s.preserves) r).trans_eq
    (s.density_displacement h r hB).symm

theorem row_projection (h : s.expands unitPhase) :
    ∀ᵐ x ∂μ, boundedCoefficients (s.weight x) s.phase := by
  have ht : ∀ᵐ x ∂μ, ∀ r i,
      term (s.weight x) s.phase r i ≤ (defect (s.weight x) s.phase r)^2 := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro i
    filter_upwards [s.shift_term r,s.defect_density h r,s.row_coefficient h r i]
      with x hx hd hc
    rw [← hx i, hd]
    exact pow_le_pow_left₀ (norm_nonneg _) hc 2
  filter_upwards [ht] with x hx
  exact fun r _ i => hx r i

def zeroSet (r : ℕ) := {x | (s.shifted r).density 2 x = 0}

omit [IsFiniteMeasure μ] in
theorem stable_zero (r : ℕ) : Stable μ (s.zeroSet r) := by
  refine ⟨measurableSet_eq_fun ((s.shifted r).density_meas 2) measurable_const, ?_⟩
  filter_upwards [(s.shifted r).density_stable 2] with x hx
  change ((s.shifted r).density 2 (twice x) = 0) = ((s.shifted r).density 2 x = 0)
  rw [hx]

theorem zero_indicator (h : s.expands unitPhase) (r : ℕ) :
    (fun x => if defect (s.weight x) s.phase r = 0 then chord r x else 0) =ᵐ[μ]
      (s.zeroSet r).indicator (fun x => ‖displacement r x‖^2) := by
  filter_upwards [s.defect_density h r] with x hx
  simp only [Set.indicator, zeroSet, Set.mem_setOf_eq, hx, displacement_sq]

theorem zero_integral (h : s.expands unitPhase) (r : ℕ) :
    (∫ x, (if defect (s.weight x) s.phase r = 0 then chord r x else 0) ∂μ) = 0 := by
  have hb := s.stable_zero r
  rw [integral_congr_ae (s.zero_indicator h r), integral_indicator hb.meas,
    ← s.density_displacement h r hb]
  have hz : (s.shifted r).density 2 =ᵐ[μ.restrict (s.zeroSet r)] 0 :=
    (ae_restrict_mem hb.meas).mono (fun _ hx => hx)
  exact (integral_congr_ae hz).trans (integral_zero _ _)

/-- Construction from ordinary L² convergence of an eigenfunction expansion. -/
def profile (h : s.expands unitPhase) : Profile μ where
  phase := s.phase
  weight := s.weight
  nonneg := Eventually.of_forall s.weight_nonneg
  total := s.row_total h
  projection := s.row_projection h
  integrable_tail m := (integrable_const 1).sub (s.head_int m)
  zero_integrable r :=
    (((displacement_square s.preserves.measurable r (μ := μ)).sq.indicator
      (s.stable_zero r).meas).congr (s.zero_indicator h r).symm)
  zero_test r := by
    rw [s.zero_integral h r]
    have hz (a : ℝ) : (if a = 0 then a else 0) = 0 := by split <;> first | assumption | rfl
    simp only [hz, integral_zero]

end
end SpectralSampling.Waves
