module

public import PriceWeyr.Moments
public import PriceWeyr.NoRate

/-!
# Dimensions, summable corrections and finite-order resolution

The statements in this entry point use the explicit monoid of binary
elementary-divisor multiplicities. Indices start at zero, both for
exponents (j means j+1) and for the order of observation (h means h+1).
Probe.Observed compares all pairs of finite binary realizations via
their eight-reader permutation counts, with equal dimension required.
Probe.realized supplies a realization of every multiplicity array.
Probe.observed_iff identifies the same relation using normalized
permutation moments over arbitrary characteristic-zero fields with
involution. No general Smith-form or similarity classification theorem
is assumed. The quantitative comparison with tensor cost is a separate
hypothesis.

* Probe.read constructs actual permutations for a primary kernel.
* Probe.cyclic_blind proves agreement of every eight-reader count up
  to the degree of a pair of irreducibles.
* Chart.unique_of_abundant covers arbitrary integer coordinates of
  infinite total weight. In particular a single primary label suffices.
* Expansion.chart_iff_of_abundant identifies the sharp constant on
  the equal-dimension kernel.
* Comparison.realize provides all small additive corrections with a
  prescribed slope on the model. The price extension to tensors lies
  outside this library.
* Binary.chart_resolution and Binary.chart_dominance give the
  summable upper bound and a simultaneous lower bound at every order.
* arbitrary_domination_iff and no_universal_rate include nonmonotone
  targets and exclude any universal faster decay.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Binary

open Filter Topology Blocks Probe

abbrev Objects := Family Label
abbrev WeyrWeights := Label × ℕ → ℝ

/-- The full array of heights, as a homomorphism from the free monoid. -/
abbrev w : Objects →+ ((Label × ℕ) →₀ ℤ) := heights

/-- Equal sizes and equal primary counts through length r. -/
def counts (r : ℕ) (x y : Objects) : Prop := agree deg r (w x) (w y)

variable {obs : ℕ → Objects → Objects → Prop}
variable {cost : Objects → Objects → ℝ} {F : Objects →+ ℝ} {B K : ℝ}

/-- Neither the existence of elementary blocks nor the availability
of distinct irreducibles of the chosen degrees is an extra premise. -/
theorem tests (necessary : ∀ {h x y}, obs h x y → counts (h / 2) x y)
    (sufficient : ∀ {h x y}, counts h x y → obs h x y) :
    Tests w deg obs :=
  ⟨columns, positive, labels, necessary, sufficient⟩

/-- In the pure primary-count model the observation hypotheses hold
without any further input. -/
theorem count_tests : Tests w deg counts := by
  refine tests ?_ (fun h => h)
  intro h x y hxy
  exact ⟨hxy.1, fun q j hj => hxy.2 q j (by omega)⟩

theorem recover (t : Tests w deg obs) {h : ℕ} {x y : Objects} (hxy : obs h x y)
    (bound : 2 * pair (degree (weights deg)) (w x) ≤ (h : ℝ)) : x = y :=
  injective (t.exact hxy bound)

/-- The sole quantitative premise for a general additive price. -/
def EqualSizeBound (F : Objects →+ ℝ) (C : ℝ) : Prop :=
  ∀ x y, pair (degree (weights deg)) (w x) = pair (degree (weights deg)) (w y) →
    ∀ R : ℝ, 0 ≤ R → (∀ i, |((w x - w y) i : ℝ)| ≤ R) → |F x - F y| ≤ C * R

/-- Exact characterization on the free monoid, without any metric
comparison hypothesis. The coefficient bound is sharp in both directions. -/
theorem price_space (F : Objects →+ ℝ) (C : ℝ) :
    EqualSizeBound F C ↔ ∃! p : ℝ × WeyrWeights,
      Expansion w F (weights deg) p.1 p.2 ∧ (∑' i, |p.2 i|) ≤ C := by
  constructor
  · intro h
    exact (Chart.mk columns.span h).existsUnique_expansion actual_blind.unbounded
  · rintro ⟨_,⟨e,h⟩,_⟩
    exact (e.chart columns.span h).bound

/-- Dimension coefficient plus an absolutely summable family, with the
metric constants on this full primary model. -/
theorem coefficients (c : Comparison w (weights deg) cost B K) (f : Dominated cost F) :
    ∃! p : ℝ × WeyrWeights, Expansion w F (weights deg) p.1 p.2 ∧
      |p.1| ≤ B ∧ (∑' i, |p.2 i|) ≤ B / 2 := by
  obtain ⟨q,_⟩ := labels 0
  let _ : Nonempty Label := ⟨q⟩
  exact c.unique columns positive f

/-- Full counts through 2n+1 copies determine the array at size n. -/
theorem exact_readout {x y : Objects} {h : ℕ} (hxy : Observed h x y)
    (bound : 2 * pair (degree (weights deg)) (w x) ≤ (h : ℝ)) : x = y :=
  injective (actual_observations.exact hxy bound)

theorem chart_resolution {C : ℝ} (c : EqualSizeBound F C) :
    Summable (worst w F (weights deg) Observed) ∧
      (∑' h, worst w F (weights deg) Observed h) ≤ 2 * C ∧
      Tendsto (fun h : ℕ => ((h : ℝ) + 1) * worst w F (weights deg) Observed h) atTop (𝓝 0) :=
  (Chart.mk columns.span c).resolution actual_blind.unbounded actual_observations

theorem uniform_bound {C : ℝ} (c : EqualSizeBound F C) :
    Antitone (worst w F (weights deg) Observed) ∧
      ∀ h : ℕ, ((h : ℝ) + 1) * worst w F (weights deg) Observed h ≤ 2 * C := by
  obtain ⟨_,_,e,_⟩ := (Chart.mk columns.span c).expansion actual_blind.unbounded
  have hm := e.antitone_worst actual_observations Observed.down
  let u := worst w F (weights deg) Observed
  refine ⟨hm,fun h => ?_⟩
  have hs : ∑ _k ∈ Finset.range (h+1), u h ≤ ∑ k ∈ Finset.range (h+1), u k :=
    Finset.sum_le_sum fun _ hk => hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  obtain ⟨hu,hb,_⟩ := chart_resolution c
  exact hs.trans ((hu.sum_le_tsum _ (fun k _ => e.worst_nonneg actual_observations k)).trans hb)

/-- With the cost comparison constant B, the full sum is at most B. -/
theorem resolution (c : Comparison w (weights deg) cost B K) (f : Dominated cost F) :
    Summable (worst w F (weights deg) Observed) ∧
      (∑' h, worst w F (weights deg) Observed h) ≤ B ∧
      Tendsto (fun h : ℕ => ((h : ℝ) + 1) * worst w F (weights deg) Observed h) atTop (𝓝 0) := by
  simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using
    chart_resolution (c.chart columns.span f).bound

/-- No comparison-cost hypothesis is needed for the class of all
additive prices satisfying the equal-dimension bound. -/
theorem chart_dominance {C : ℝ} (hC : 0 < C) {u : ℕ → ℝ}
    (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) :
    (∃ F, EqualSizeBound F C ∧ ∃ r : ℝ, 0 < r ∧
      ∀ h, r * u h ≤ worst w F (weights deg) Observed h) ↔ Summable u := by
  have he (F : Objects →+ ℝ) : EqualSizeBound F C ↔ Chart w F (weights deg) C :=
    ⟨fun h => ⟨columns.span,h⟩, fun p => p.bound⟩
  simp only [he]
  exact chart_domination_iff actual_blind actual_observations columns.span hC hu hm

theorem dominance (c : Comparison w (weights deg) cost B K)
    {u : ℕ → ℝ} (hu : ∀ h, 0 ≤ u h) (hm : Antitone u) :
    (∃ F, Dominated cost F ∧ ∃ r : ℝ, 0 < r ∧
      ∀ h, r * u h ≤ worst w F (weights deg) Observed h) ↔ Summable u :=
  domination_iff actual_blind actual_observations (fun _ f => ⟨_, c.chart columns.span f⟩)
    c.realizes (div_pos c.positive (lt_of_lt_of_le zero_lt_one c.loss)) hu hm

theorem escape_rate (c : Comparison w (weights deg) cost B K)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ F, Dominated cost F ∧ ∀ A : ℝ, ∃ᶠ h in atTop,
      A * |ε h| < ((h : ℝ)+1) * worst w F (weights deg) Observed h :=
  no_universal_rate actual_blind actual_observations (fun _ f => ⟨_, c.chart columns.span f⟩)
    c.realizes (div_pos c.positive (lt_of_lt_of_le zero_lt_one c.loss)) hε

end PhasePrices.Weyr.Binary
