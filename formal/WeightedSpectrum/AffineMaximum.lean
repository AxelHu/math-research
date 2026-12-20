import WeightedSpectrum.AffineSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A maximizer exists on the full simplex, with the continuous
zero-coordinate convention for x log x. The result is about genuine
maxima, independent of any asymptotic variational formula. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset

theorem shannon_continuous (T : Finset Label) : Continuous (shannon T) :=
  (continuous_finset_sum T fun g _ => Real.continuous_mul_log.comp
    (continuous_apply g : Continuous fun u : Label → ℝ => u g)).neg

theorem duration_continuous (T : Finset Label) : Continuous (duration T) :=
  continuous_finset_sum T fun g _ =>
    (continuous_apply g : Continuous fun u : Label → ℝ => u g).mul_const (-Real.log g.1)

theorem divergence_continuous (T : Finset Label) (p : Label → ℝ) :
    Continuous (fun u => divergence T u p) := by
  unfold divergence
  simp only [mul_sub]
  exact continuous_finset_sum T fun g _ =>
    (Real.continuous_mul_log.comp (continuous_apply g)).sub
      ((continuous_apply g : Continuous fun u : Label → ℝ => u g).mul_const (Real.log (p g)))

namespace System
variable (S : System)

theorem simplex_nonempty (n : ℕ) : (S.simplex n).Nonempty := by
  have h : S.Law n (S.products n) (S.reference (1/2) n) :=
    ⟨Subset.rfl, fun _ hg => S.reference_pos (by norm_num) (by norm_num) hg,
      S.reference_total _ _⟩
  obtain ⟨u,hu,_⟩ := h.zero_extension (fun _ => 0)
  exact ⟨u,hu⟩

theorem score_continuous (p : Label → ℝ) {n : ℕ} (hn : 0 < n) :
    ContinuousOn (fun u => score (S.products n) u p) (S.simplex n) := by
  have ht := (duration_continuous (S.products n)).continuousOn (s := S.simplex n)
  have hp : ∀ u ∈ S.simplex n, duration (S.products n) u ≠ 0 :=
    fun _ hu => (simplex_duration_pos hn hu).ne'
  have hh := (shannon_continuous (S.products n)).continuousOn.div ht hp
  have hk := ((continuous_const (y := (1/16 : ℝ))).mul
    (divergence_continuous (S.products n) p)).continuousOn.div ht hp
  exact (continuousOn_const.inf hh).sub hk

theorem strong_maximum (α : ℝ) {n : ℕ} (hn : 0 < n) :
    IsGreatest (S.values α n) (S.strong α n) := by
  obtain ⟨u,hu,hm⟩ := (S.simplex_compact n).exists_isMaxOn (S.simplex_nonempty n)
    (S.score_continuous (S.reference α n) hn)
  have hg : IsGreatest (S.values α n) (score (S.products n) u (S.reference α n)) := by
    rw [simplex_values]
    refine ⟨⟨u,hu,rfl⟩, ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hm hv
  rw [strong, hg.csSup_eq]
  exact hg

theorem strong_attained (α : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ (T : Finset Label) (ν : Label → ℝ), S.Law n T ν ∧
      S.strong α n = score T ν (S.reference α n) :=
  (S.strong_maximum α hn).1

end System
end WeightedSpectrum.Affine
