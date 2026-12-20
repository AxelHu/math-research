import AnalyticOverlaps.LimitConclusion

/-! The numerical all-level estimate and the two limits, in terms of
the actual continuous maps. The analytic inputs for the refinements
do not use the Section 4 initial report. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Filter
open scoped Classical Topology

variable {Λ I : Type} [Fintype Λ] [Nonempty Λ] [MetricSpace I] [CompactSpace I]
variable {f : Λ → C(I,I)} {p : Λ → ℝ}
variable {a K n ℓ : ℕ} {δ γ c C₀ J D χ : ℝ} {e : ℕ → ℝ}

omit [Nonempty Λ] in
/-- At each fixed positive n the exact sum is the entropy lost in the
initial finite report. The last nonzero term can occur arbitrarily late. -/
theorem product_series (hp : ∀ i, 0 < p i) (ha : 1 ≤ a) (hn : 1 ≤ n)
    (f : Λ → C(I,I)) :
    HasSum (slotGain p (value f n) a) (randomInfo p f n - firstInfo p (value f) a n) := by
  rw [randomInfo_eq hp]
  exact slotGain_sum hp ha hn (value f n)

/-- All gains together cost at most 6 C a n e_low + 4 J. This holds
without assuming any rate of decay for e or any uniform separation. -/
theorem all_refinements (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hf : Nonexpanding f)
    (ha : K+1 ≤ a) (hγ : 0 ≤ γ) (hr : 4 * γ * ℓ * Real.log 2 ≤ δ)
    (hrate : 2 * bitLog (Fintype.card Λ) + bitLog (1/leastMass p) + 4 ≤ γ*K)
    (hg : GraphInput p f K a ℓ δ)
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (hc : 0 < c) (hC : 0 ≤ C₀) (hJ : 0 ≤ J)
    (hbudget : CubeBudget (A := fun _ => C(I,I)) p (mapWord f) e c C₀ J) :
    (∀ᶠ n in atTop, (∑' r, slotGain p (value f n) a r) ≤ totalCost C₀ J c e a n) ∧
      Tendsto (fun n : ℕ => (∑' r, slotGain p (value f n) a r) / n) atTop (𝓝 0) := by
  letI : ∀ n, Fintype (Products f n) := fun n => Set.fintypeRange (mapWord f n)
  have ha1 : 1 ≤ a := by omega
  have hfit := fun n r => hf.twoPieces.fits (value_onto f) n K r
  have hl := rows_lower (value_onto f) hp hp1 hγ hr hrate hg
  have hu := rows_upper (value_onto f) ha hfit (cube_value hbudget)
  have hall := all_levels he he0 ha1 hc hC hJ
    (fun n => slotGain_nonneg hp (value f n) a) hl hu
  constructor
  · filter_upwards [hall, eventually_ge_atTop 1] with n hall' hn
    have hs := product_series hp ha1 hn f
    rw [hs.tsum_eq]
    have ht := (hasSum_iff_tendsto_nat_of_nonneg (slotGain_nonneg hp (value f n) a) _).mp hs
    exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds hall'
  · refine (quotient_tendsto hp he he0 ha1 hc hC hJ hl hu).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [(product_series hp ha1 hn f).tsum_eq, randomInfo_eq hp]

/-- In the nonprojective argument the comparison graphs need only be
constructed under the contrary hypothesis of a strict entropy gap. -/
theorem rate_by_contradiction (hp : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hf : Nonexpanding f) (hg : D*χ < randomRate hp hp1 hf → GuardScheme p f)
    (hi : ∀ j : ℕ, 0 < j → DoubleReport p f j (D*χ))
    (he : Antitone e) (he0 : Tendsto e atTop (𝓝 0))
    (hc : 0 < c) (hC : 0 ≤ C₀) (hJ : 0 ≤ J)
    (hbudget : CubeBudget (A := fun _ => C(I,I)) p (mapWord f) e c C₀ J) :
    randomRate hp hp1 hf ≤ D*χ :=
  le_of_not_gt fun h => (not_lt_of_ge
    (entropy_rate hp hp1 hf (hg h) hi he he0 hc hC hJ hbudget).2) h

end AnalyticOverlaps.Limit
