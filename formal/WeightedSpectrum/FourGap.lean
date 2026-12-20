import WeightedSpectrum.FourEvents
import WeightedSpectrum.FourBounds

/-! The spatial and map scores refer to the very same source. A
fixed positive gap separates even the spatial limsup from the infimum
over all positive original lengths. -/

noncomputable section
namespace WeightedSpectrum.Four
open MeasureTheory Filter Finset
open Affine (streamLaw gridEntropy duration divergence score upperDimension)

namespace System
variable (S : System) (p : Law)

def mapProb (n : ℕ) (g : Label) : ℝ :=
  (streamLaw (symbolLaw p)).real {z | S.output (block n z) = g}

theorem mapProb_eq (n : ℕ) : S.mapProb p n = S.reference p n :=
  funext (fun g => map_mass p S n g)

theorem exact_maximum {n : ℕ} (hn : 0 < n) :
    IsGreatest ((fun u => score (S.products n) u (S.mapProb p n)) '' S.simplex n)
      (S.strong p n) := by
  rw [S.mapProb_eq]
  exact S.strong_maximum p hn

theorem strong_le {n : ℕ} (hn : 0 < n) : S.strong p n ≤ 1 := by
  obtain ⟨u,hu,he⟩ := (S.strong_maximum p hn).1
  have ht : ∑ g ∈ S.products n, u g = 1 := hu.2
  have h0 : ∀ g, 0 ≤ u g := hu.1.1
  have hkl : 0 ≤ divergence (S.products n) u (S.reference p n) := by
    have heq : 0 = ∑ g ∈ S.products n, (u g - S.reference p n g) := by
      rw [sum_sub_distrib, ht, S.reference_total, sub_self]
    refine heq.le.trans (sum_le_sum fun g hg => ?_)
    have hv := S.reference_pos p hg
    rcases (h0 g).eq_or_lt with h|h
    · rw [← h, zero_mul]
      exact sub_nonpos.mpr hv.le
    · have hx := Real.log_le_sub_one_of_pos (div_pos hv h)
      rw [Real.log_div hv.ne' h.ne'] at hx
      have hm := mul_le_mul_of_nonneg_left hx h.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at hm
      linarith only [hm]
  have hp := S.simplex_duration hn hu
  change score (S.products n) u (S.reference p n) = S.strong p n at he
  rw [← he, score]
  exact (sub_le_self _ (by positivity)).trans (min_le_left _ _)

end System

namespace Example

def barrier : ℝ := 1 - (1/16) * (U-E) / T

theorem barrier_lt : 7/8 + 1/2^24 < barrier := numerical_gap

theorem barrier_le {n : ℕ} (hn : 0 < n) : barrier ≤ model.strong law n :=
  H.code.all_lengths L.code (Nat.succ_pos _)
    (count_pos H) (count_pos L) (log_count H) (log_count L)
    time_pos time_upper cost_bound hn

theorem infimum_bound : barrier ≤ sInf (model.strong law '' Set.Ioi 0) := by
  refine le_csInf ⟨_,1,Nat.zero_lt_one,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  exact barrier_le hn

theorem liminf_bound : barrier ≤ liminf (model.strong law) atTop := by
  have hx : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop
    (hx.mono fun _ h => model.strong_le law h)) (hx.mono fun _ h => barrier_le h)

theorem grid_gap :
    limsup (fun t : ℕ => gridEntropy (streamLaw (System.symbolLaw law)) model.code t / t)
      atTop + 1/2^24 < sInf (model.strong law '' Set.Ioi 0) :=
  (add_le_add_left grid_upper _).trans_lt (barrier_lt.trans_le infimum_bound)

theorem grid_liminf_gap :
    limsup (fun t : ℕ => gridEntropy (streamLaw (System.symbolLaw law)) model.code t / t)
      atTop + 1/2^24 < liminf (model.strong law) atTop :=
  (add_le_add_left grid_upper _).trans_lt (barrier_lt.trans_le liminf_bound)

theorem every_stationary_gap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : model.Stationary law μ) :
    upperDimension μ + 1/2^24 < sInf (model.strong law '' Set.Ioi 0) :=
  (add_le_add_left (upper_bound h) _).trans_lt (barrier_lt.trans_le infimum_bound)

end Example
end WeightedSpectrum.Four
