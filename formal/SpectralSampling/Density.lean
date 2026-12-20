import SpectralSampling.Translate

/-!
# Conditional energy on invariant events

The bounded Borel representative is set to zero on exceptional rows.
This allows all later tests to use measurable sets on the original
space rather than passing to a completed sigma-algebra.
-/

namespace SpectralSampling.Waves
noncomputable section
open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℝ} (s : Waves μ)

theorem weight_nonneg (x : ℝ) (i : ℕ) : 0 ≤ s.weight x i := sq_nonneg _

theorem head_nonneg (m : ℕ) (x : ℝ) : 0 ≤ s.head m x :=
  Finset.sum_nonneg (fun i _ => s.weight_nonneg x i)

theorem head_mono {m n : ℕ} (h : m ≤ n) : s.head m ≤ s.head n :=
  fun x => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i _ _ => s.weight_nonneg x i)

def good (C : ℝ) := {x | ∀ m, s.head m x ≤ C^2}

theorem good_meas (C : ℝ) : MeasurableSet (s.good C) := by
  rw [show s.good C = ⋂ m, {x | s.head m x ≤ C^2} by ext x; simp [good]]
  exact MeasurableSet.iInter (fun m => measurableSet_le (s.head_meas m) measurable_const)

open Classical in
def density (C : ℝ) (x : ℝ) := if x ∈ s.good C then ∑' i, s.weight x i else 0

theorem density_sum {x C : ℝ} (hx : x ∈ s.good C) :
    HasSum (s.weight x) (s.density C x) := by
  have hs := summable_of_sum_range_le (s.weight_nonneg x) (c := C^2) hx
  rw [density, if_pos hx]
  exact hs.hasSum

theorem density_bound (C x : ℝ) : ‖s.density C x‖ ≤ C^2 := by
  unfold density
  split
  next hx =>
    rw [Real.norm_of_nonneg (tsum_nonneg (s.weight_nonneg x))]
    exact (s.density_sum hx).summable.tsum_le_of_sum_range_le hx
  next => rw [norm_zero]; exact sq_nonneg C

theorem density_limit (C x : ℝ) :
    Tendsto (fun m => (s.good C).indicator (s.head m) x) atTop (𝓝 (s.density C x)) := by
  by_cases hx : x ∈ s.good C
  · simp only [Set.indicator_of_mem hx]
    exact (s.density_sum hx).tendsto_sum_nat
  · simp only [Set.indicator_of_notMem hx, density, if_neg hx]
    exact tendsto_const_nhds

theorem density_meas (C : ℝ) : Measurable (s.density C) :=
  measurable_of_tendsto_metrizable
    (fun m => (s.head_meas m).indicator (s.good_meas C)) (tendsto_pi_nhds.mpr (s.density_limit C))

theorem density_stable (C : ℝ) : ∀ᵐ x ∂μ, s.density C (twice x) = s.density C x := by
  have he : ∀ᵐ x ∂μ, ∀ m, s.head m (twice x) = s.head m x := ae_all_iff.mpr s.head_stable
  filter_upwards [he] with x hx
  refine tendsto_nhds_unique ((s.density_limit C (twice x)).congr' ?_) (s.density_limit C x)
  filter_upwards with m
  have hh : twice x ∈ s.good C ↔ x ∈ s.good C := by
    change (∀ m, s.head m (twice x) ≤ C^2) ↔ ∀ m, s.head m x ≤ C^2
    simp only [hx]
  by_cases hg : x ∈ s.good C
  · rw [Set.indicator_of_mem (hh.mpr hg), Set.indicator_of_mem hg, hx]
  · rw [Set.indicator_of_notMem (mt hh.mp hg), Set.indicator_of_notMem hg]

variable [IsFiniteMeasure μ]

theorem density_int (C : ℝ) : Integrable (s.density C) μ :=
  bounded_integrable (s.density_meas C) (s.density_bound C)

theorem good_ae {f : ℝ → ℂ} (hf : Square μ f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (he : s.expands f) : ∀ᵐ x ∂μ, x ∈ s.good C := by
  change ∀ᵐ x ∂μ, ∀ m, s.head m x ≤ C^2
  rw [ae_all_iff]
  intro m
  refine stable_comparison (s.head_meas m) measurable_const (s.head_int m)
    (integrable_const _) (s.head_stable m) (Eventually.of_forall (fun _ => rfl)) ?_
  intro B hB
  have hu := s.local_energy hB hf hb he
  refine le_trans (ge_of_tendsto hu ?_) ?_
  · filter_upwards [eventually_ge_atTop m] with n hn
    exact integral_mono (s.head_int m).restrict (s.head_int n).restrict (s.head_mono hn)
  · exact integral_mono hf.sq.restrict (integrable_const _) (fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (hb x) _)

theorem density_identity {f : ℝ → ℂ} (hf : Square μ f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (he : s.expands f) {B : Set ℝ} (hB : Stable μ B) :
    (∫ x in B, s.density C x ∂μ) = ∫ x in B, ‖f x‖^2 ∂μ := by
  have hgood := ae_restrict_of_ae (s := B) (s.good_ae hf hb he)
  refine tendsto_nhds_unique ?_ (s.local_energy hB hf hb he)
  refine tendsto_integral_of_dominated_convergence (fun _ => C^2)
    (fun m => (s.head_meas m).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro m
    filter_upwards [hgood] with x hx
    rw [Real.norm_of_nonneg (s.head_nonneg m x)]
    exact hx m
  · filter_upwards [hgood] with x hx
    exact (s.density_sum hx).tendsto_sum_nat

theorem row_total (he : s.expands unitPhase) : ∀ᵐ x ∂μ, HasSum (s.weight x) 1 := by
  have hg := s.good_ae unit_square (fun x => (phase_norm x).le) he
  have hd : (fun _ => (1:ℝ)) ≤ᵐ[μ] s.density 1 := by
    refine stable_comparison measurable_const (s.density_meas 1) (integrable_const _)
      (s.density_int 1) (Eventually.of_forall (fun _ => rfl)) (s.density_stable 1) ?_
    intro B hB
    rw [s.density_identity unit_square (fun x => (phase_norm x).le) he hB]
    simp only [phase_norm, one_pow, le_refl]
  filter_upwards [hg,hd] with x hx hl
  have ht := s.density_sum hx
  have hu := (le_abs_self (s.density 1 x)).trans (s.density_bound 1 x)
  rw [one_pow] at hu
  rwa [le_antisymm hu hl] at ht

end
end SpectralSampling.Waves
