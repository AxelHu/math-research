import EntropySlopes.Gaussian.Unbounded

/-!
# The weak one-third estimate on arbitrary, possibly unbounded signals

The threshold is non-strict. For any finite list of times we first
lower it a little, then take one common truncation for all those times.
Only after this finite argument do we restore the exact threshold.
-/

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace EntropySlopes.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {d B : ℕ} {s C δ : ℝ}

open Finset

variable {X : Ω → Fin d → ℝ} (hm : Measurable X) (μ : Measure Ω) [IsFiniteMeasure μ]

def near (X : Ω → Fin d → ℝ) (μ : Measure Ω) (m : ℕ) :=
  ((μ.prod μ).prod (μ.prod μ)).real {p | (2:ℝ)^m * normDiff X p ≤ 1}

theorem near_clipped (m n : ℕ) :
    (clipped hm n).nearMass (μ.restrict (window X n)) m =
      ((μ.prod μ).prod (μ.prod μ)).real
        ({p | (2:ℝ)^m * normDiff X p ≤ 1} ∩ box (window X n)) := by
  unfold Observation.nearMass
  rw [Measure.prod_restrict,Measure.prod_restrict,measureReal_restrict_apply
    (measurableSet_le ((clipped hm n).measurable_radius.const_mul _) measurable_const)]
  congr 1
  ext p
  apply and_congr_left
  intro hp
  simp only [Set.mem_setOf_eq,Observation.radius,normDiff,
    clipped_eq hm hp.1.1,clipped_eq hm hp.1.2,clipped_eq hm hp.2.1,clipped_eq hm hp.2.2]

theorem near_limit (m : ℕ) :
    Tendsto (fun n => (clipped hm n).nearMass (μ.restrict (window X n)) m)
      atTop (𝓝 (near X μ m)) := by
  let A := {p | (2:ℝ)^m * normDiff X p ≤ 1}
  have h : Monotone (fun n => A ∩ box (window X n)) :=
    fun _ _ hn => Set.inter_subset_inter_right _ (boxes_mono X hn)
  have he := tendsto_measure_iUnion_atTop (μ := (μ.prod μ).prod (μ.prod μ)) h
  rw [← Set.inter_iUnion,boxes_cover,Set.inter_univ] at he
  simp_rw [near_clipped]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp he

theorem large_scales (ha : HasNoiseData d B)
    (hC : 0 < C) (hf : DyadicBound X μ s C) (hδ : 0 < δ) (hd : δ ≤ 1) (hg : Gap s δ)
    {p : ℝ} (hp : 0 < p) (T : Finset ℕ)
    (hT : ∀ i ∈ T, (5:ℝ)^d * C * p^3 ≤ 2^(s*i) * near X μ i) (hX : Measurable X) :
    δ * p * T.card ≤ 888 * μ.real Set.univ * (budget d (B+9000))^2 := by
  have ht : Tendsto (fun r : ℝ => δ * r * T.card) (𝓝[<] p) (𝓝 (δ * p * T.card)) :=
    (show Continuous (fun r : ℝ => δ * r * T.card) by fun_prop).continuousWithinAt
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with r hr hr'
  change r < p at hr
  change 0 < r at hr'
  have hP : 0 < (5:ℝ)^d*C := by positivity
  have he : ∀ᶠ n : ℕ in atTop, ∀ i ∈ T,
      r^3 ≤ (clipped hX n).additive (μ.restrict (window X n)) s C i := by
    rw [T.eventually_all]
    intro i hi
    have hp' := (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hr hr'.le
      (show 3 ≠ 0 by decide)) hP).trans_le (hT i hi)
    have he' := (near_limit hX μ i).const_mul ((2:ℝ)^(s*i))
    filter_upwards [he'.eventually_const_lt hp'] with n hn
    exact le_of_mul_le_mul_left
      (hn.le.trans ((clipped hX n).near_normalized _ hC s i)) hP
  obtain ⟨n,hn⟩ := he.exists
  have h := (clipped hX n).weak_third _ ha hC (clipped_Frostman hX μ hf n)
    hδ hd hg hr' T hn
  rw [measureReal_restrict_apply_univ] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (measureReal_mono (Set.subset_univ _)) (by norm_num)) (sq_nonneg _))

end EntropySlopes.Gaussian
