import CornerHoles
import CornerCriterion

/-! Exclude density points in each fixed separation class. This proves
the intersection-parameter input directly in the chart. -/
noncomputable section
namespace CornerProjection
open Set Filter MeasureTheory MeasureTheory.Measure Metric Topology
open scoped ENNReal NNReal MeasureTheory

namespace Ratio
variable (p : Ratio)

theorem no_density {c : ℝ} (hc : 0 < c) : volume (p.collisions ∩ p.spaced c) = 0 := by
  classical
  let G := p.collisions ∩ p.spaced c
  by_contra hn
  have dens (k : ℕ) := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
    (volume : Measure ℝ) G k
  obtain ⟨t,⟨ht,_⟩,hdens⟩ := exists_mem_of_measure_ne_zero_of_ae hn (ae_all_iff.2 dens)
  change ¬ InjOn (proj t) p.dust at ht
  unfold InjOn at ht
  push Not at ht
  obtain ⟨z,hz,y,hy,he,hne⟩ := ht
  have hd : 0 < |z.2-y.2| := by
    apply abs_pos.mpr
    intro hx
    have hy' := sub_eq_zero.mp hx
    apply hne
    refine Prod.ext ?_ hy'
    unfold proj at he
    rw [hy'] at he
    exact add_right_cancel he
  let a := |z.2-y.2|/2
  have ha : 0 < a := half_pos hd
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+|t|)/a/(c/4))
  have hk' := (div_lt_iff₀ (by positivity : 0 < c/4)).mp hk
  let δ := fun n : ℕ => c/4*p.d^n
  have hw (n : ℕ) : ∃ w : ℝ, p.d^n < a →
      t ∈ closedBall w (k*δ n) ∧ Disjoint (closedBall w (δ n)) G := by
    by_cases h : p.d^n < a
    · obtain ⟨w,hw,hs⟩ := p.hole_at hz hy he hd hc n h
      refine ⟨w,fun _ => ⟨?_,hs.mono_right inter_subset_right⟩⟩
      rw [mem_closedBall,dist_comm,Real.dist_eq]
      refine hw.trans ?_
      change p.d^n*(1+|t|)/a ≤ k*(c/4*p.d^n)
      rw [mul_div_assoc, mul_comm (p.d^n), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk'.le (pow_nonneg p.pos.le n)
    exact ⟨0,fun h' => (h h').elim⟩
  choose w h using hw
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one
  have hd' : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => ?_)⟩
    · simpa only [mul_zero] using hpow.const_mul (c/4)
    · exact mul_pos (by positivity) (pow_pos p.pos n)
  have hl := hdens k w δ hd' ((hpow.eventually_lt_const ha).mono fun n hu => (h n hu).1)
  obtain ⟨n,hg',hu⟩ := ((hl.eventually_const_lt (by norm_num : (0:ℝ≥0∞) < 1)).and
    (hpow.eventually_lt_const ha)).exists
  have he' := (h n hu).2.symm.inter_eq
  rw [he',measure_empty,ENNReal.zero_div] at hg'
  exact lt_irrefl _ hg'

theorem almost_no_spacing : ∀ᵐ t : ℝ, t ∈ p.collisions → ¬ ∃ c > 0, t ∈ p.spaced c := by
  rw [ae_iff]
  have hsub : {t | ¬ (t ∈ p.collisions → ¬ ∃ c > 0, t ∈ p.spaced c)} ⊆
      ⋃ m : ℕ, p.collisions ∩ p.spaced (1/((m:ℝ)+1)) := by
    intro t ht
    simp only [mem_setOf_eq,Classical.not_imp,not_not] at ht
    obtain ⟨h, c, hc, hst⟩ := ht
    obtain ⟨m,hm⟩ := exists_nat_gt (1/c)
    have hcm : 1/((m:ℝ)+1) ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hc).mp hm]
    refine mem_iUnion.mpr ⟨m,h,fun n i j hij => ?_⟩
    exact (mul_le_mul_of_nonneg_right hcm (pow_nonneg p.pos.le _)).trans (hst n i j hij)
  exact measure_mono_null hsub (measure_iUnion_null fun m => p.no_density (by positivity))

theorem intersections : p.IntersectionParameters := by
  unfold IntersectionParameters
  filter_upwards [p.almost_no_spacing] with t ht
  intro h
  exact nonpos_iff_eq_zero.mp (le_of_not_gt fun hp => ht h (p.spaced_of_positive hp))

end Ratio
end CornerProjection
