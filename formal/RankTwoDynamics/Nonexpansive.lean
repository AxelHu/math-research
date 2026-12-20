import RankTwoDynamics.InteriorPush

/-! Nonexpansion of the internal restriction and the sharp Lipschitz
constant two for the full laws and accumulated losses. All estimates
also apply at the chain limits. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter Topology

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (D : Dimension X) (op : Operations X) (μ ν : ProbabilityMeasure X)

theorem variation_with_offset {c b : ℝ} (hb : InteriorBound D μ ν c b) :
    interiorVariation D μ ν + |c| ≤ b := by
  apply le_sub_iff_add_le.mp
  apply variation_le
  intro f hf
  have hn : InteriorTest D (fun x => -f x) := by
    refine ⟨hf.measurable.neg, ?_, ?_⟩
    · intro x
      rw [abs_neg]
      exact hf.bound x
    intro x hx
    rw [hf.outside x hx, neg_zero]
  have hp := hb f hf
  have hm := hb _ hn
  rw [integral_neg, integral_neg] at hm
  rw [abs_le] at hp hm
  rw [sub_zero, abs_le]
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
    constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2]
  rw [abs_of_nonpos h]
  constructor <;> linarith only [hp.1, hp.2, hm.1, hm.2]

theorem loss_from_bound (hd : Measurable D.dim) {b c : ℝ}
    (hb : InteriorBound D μ ν c b) :
    |internal D μ - internal D ν - c| ≤ b := by
  have hm := interior_measurable D hd
  have hf : InteriorTest D (bit (interiorSet D)) := by
    refine ⟨measurable_const.indicator hm, ?_, fun x hx => Set.indicator_of_notMem hx _⟩
    intro x
    rw [abs_of_nonneg (bit_nonneg _ _)]
    exact bit_le _ _
  have hh := hb _ hf
  rw [bit_mass hm, bit_mass hm] at hh
  exact hh

theorem internal_nonexpansive (h : D.dim ⊤ = 2) (n : ℕ) :
    interiorVariation D (op.iterate μ n) (op.iterate ν n) ≤ interiorVariation D μ ν :=
  variation_le _ _ _ (interior_bound_iterate μ ν D op h (variation_bound D μ ν) n)

theorem internal_nonexpansive_limit (h : D.dim ⊤ = 2)
    {α β : ProbabilityMeasure X} {s t : Finset X}
    (hα : ChainLimit op μ α s) (hβ : ChainLimit op ν β t) :
    interiorVariation D α β ≤ interiorVariation D μ ν :=
  variation_le _ _ _ (interior_bound_limit μ ν D op h (variation_bound D μ ν) hα hβ)

include D in
theorem rank_two_tv (h : D.dim ⊤ = 2) (n : ℕ) :
    tv (op.iterate μ n) (op.iterate ν n) ≤ 2 * tv μ ν := by
  simpa only [h, Nat.cast_ofNat] using D.tv_iterate μ ν op n

include D in
theorem rank_two_tv_limit (h : D.dim ⊤ = 2)
    {α β : ProbabilityMeasure X} {s t : Finset X}
    (hα : ChainLimit op μ α s) (hβ : ChainLimit op ν β t) :
    tv α β ≤ 2 * tv μ ν := by
  have ht : Tendsto (fun n => op.remaining μ n + 2 * tv μ ν + op.remaining ν n)
      atTop (𝓝 (2 * tv μ ν)) := by
    simpa using (hα.rate.add_const (2 * tv μ ν)).add hβ.rate
  apply ge_of_tendsto' ht
  intro n
  refine (tv_triangle _ (op.iterate ν n) _).trans (add_le_add ?_ (hβ.tv_le_remaining n))
  apply (tv_triangle _ (op.iterate μ n) _).trans
  rw [tv_comm α]
  exact add_le_add (hα.tv_le_remaining n) (rank_two_tv D op μ ν h n)

include D in
theorem accumulated_lipschitz (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (n : ℕ) :
    |(op.remaining μ 0 - op.remaining μ n) - (op.remaining ν 0 - op.remaining ν n)| ≤
      2 * tv μ ν := by
  have hh := loss_from_bound D _ _ hd (interior_bound_iterate μ ν D op h
    (initial_loss_bound D μ ν hd) n)
  have he := internal_between op μ D hd h 0 n
  have hf := internal_between op ν D hd h 0 n
  rw [Nat.add_zero] at he hf
  rw [← he, ← hf]
  change |(internal D μ - internal D (op.iterate μ n)) -
    (internal D ν - internal D (op.iterate ν n))| ≤ _
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1, hh.2]

include D in
theorem tail_lipschitz (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    |op.remaining μ 0 - op.remaining ν 0| ≤ 2 * tv μ ν := by
  obtain ⟨α, _, hα, _⟩ := D.variation_limit op μ hd
  obtain ⟨β, _, hβ, _⟩ := D.variation_limit op ν hd
  have hh := loss_from_bound D α β hd (interior_bound_limit μ ν D op h
    (initial_loss_bound D μ ν hd) hα hβ)
  rw [← internal_limit op μ D hd h hα 0, ← internal_limit op ν D hd h hβ 0]
  change |(internal D μ - internal D α) - (internal D ν - internal D β)| ≤ _
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1, hh.2]

end LinearRate.RankTwo
