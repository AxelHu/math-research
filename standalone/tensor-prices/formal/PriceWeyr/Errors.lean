module

public import PriceWeyr.Budget

/-!
# Worst errors over all dimensions

At index h two objects have the same observations through h+1 copies.
Observation agreement here includes equality of the underlying dimensions,
which need not be detectable from one copy. No claim about the particular
observation procedure is assumed beyond the stated visibility implication.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

open Filter Topology

variable {ι M : Type*} [AddCommMonoid M]

/-- The geometric input for the upper bound. The capacity estimate follows
from the monotonicity of the Weyr heights down each column. -/
structure Observations (w : M →+ (ι →₀ ℤ)) (d level : ι → ℕ)
    (obs : ℕ → M → M → Prop) : Prop where
  positive (i : ι) : 0 < level i
  nonneg (x : M) (i : ι) : 0 ≤ w x i
  cap (x : M) (i : ι) : (w x i : ℝ) * (level i : ℝ) ≤ pair (degree d) (w x)
  same {h : ℕ} {x y : M} : obs h x y → pair (degree d) (w x) = pair (degree d) (w y)
  visible {h : ℕ} {x y : M} : obs h x y → ∀ i, 2 * level i ≤ h → w x i = w y i

/-- All normalized errors at order h+1. Include zero even for an empty test family. -/
def errors (w : M →+ (ι →₀ ℤ)) (F : M →+ ℝ) (d : ι → ℕ)
    (obs : ℕ → M → M → Prop) (h : ℕ) : Set ℝ :=
  insert 0 {r | ∃ x y, obs h x y ∧ 0 < pair (degree d) (w x) ∧
    r = |F x - F y| / pair (degree d) (w x)}

/-- The supremum over all pairs of all positive sizes. -/
def worst (w : M →+ (ι →₀ ℤ)) (F : M →+ ℝ) (d : ι → ℕ)
    (obs : ℕ → M → M → Prop) (h : ℕ) : ℝ :=
  sSup (errors w F d obs h)

variable {w : M →+ (ι →₀ ℤ)} {F : M →+ ℝ} {d level : ι → ℕ} {b C : ℝ}
variable {obs : ℕ → M → M → Prop} {a : ι → ℝ} {h : ℕ} {x y : M}

theorem Observations.entry (o : Observations w d level obs) (hxy : obs h x y) (i : ι) :
    |((w x - w y) i : ℝ)| ≤ pair (degree d) (w x) / (level i : ℝ) := by
  have hp : 0 < (level i : ℝ) := by exact_mod_cast o.positive i
  have hx : (0 : ℝ) ≤ w x i := by exact_mod_cast o.nonneg x i
  have hy : (0 : ℝ) ≤ w y i := by exact_mod_cast o.nonneg y i
  rw [sub_apply, Int.cast_sub, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ hy).trans ((le_div_iff₀ hp).mpr (o.cap x i))
  · rw [o.same hxy]
    exact (sub_le_self _ hx).trans ((le_div_iff₀ hp).mpr (o.cap y i))

theorem Expansion.normalized (e : Expansion w F d b a) (o : Observations w d level obs)
    (hxy : obs h x y) (hn : 0 < pair (degree d) (w x)) :
    |F x - F y| / pair (degree d) (w x) ≤ envelope level a h := by
  apply (div_le_iff₀ hn).mpr
  rw [e.difference, map_sub, sub_eq_zero.mpr (o.same hxy), mul_zero, zero_add, pair_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((term_summable o.positive e.summable h).sum_le_tsum (w x - w y).support
      (fun i _ => term_nonneg level a i h)) hn.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hv : h < 2 * level i
  · rw [abs_mul, term, ite_eq_left hv, ← mul_div_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (o.entry hxy i) (abs_nonneg _)
  · rw [term, ite_eq_right hv, sub_apply, o.visible hxy i (not_lt.mp hv)]
    simp

theorem Expansion.upper (e : Expansion w F d b a) (o : Observations w d level obs) (h : ℕ) :
    envelope level a h ∈ upperBounds (errors w F d obs h) := by
  rintro _ (rfl | ⟨x, y, hxy, hn, rfl⟩)
  · exact envelope_nonneg level a h
  · exact e.normalized o hxy hn

theorem Expansion.worst_le (e : Expansion w F d b a) (o : Observations w d level obs) (h : ℕ) :
    worst w F d obs h ≤ envelope level a h :=
  csSup_le ⟨0, Set.mem_insert _ _⟩ (e.upper o h)

theorem Expansion.worst_nonneg (e : Expansion w F d b a) (o : Observations w d level obs)
    (h : ℕ) : 0 ≤ worst w F d obs h :=
  le_csSup ⟨_, e.upper o h⟩ (Set.mem_insert _ _)

theorem Expansion.le_worst (e : Expansion w F d b a) (o : Observations w d level obs)
    (hxy : obs h x y) (hn : 0 < pair (degree d) (w x)) :
    |F x - F y| / pair (degree d) (w x) ≤ worst w F d obs h :=
  le_csSup ⟨_, e.upper o h⟩ (Or.inr ⟨x, y, hxy, hn, rfl⟩)

theorem Expansion.antitone_worst (e : Expansion w F d b a) (o : Observations w d level obs)
    (nest : ∀ {h k x y}, h ≤ k → obs k x y → obs h x y) :
    Antitone (worst w F d obs) := by
  intro h k hle
  apply csSup_le (show (errors w F d obs k).Nonempty from ⟨0,Set.mem_insert _ _⟩)
  rintro _ (rfl | ⟨x,y,hxy,hn,rfl⟩)
  · exact e.worst_nonneg o h
  · exact e.le_worst o (nest hle hxy) hn

theorem Expansion.summable_worst (e : Expansion w F d b a) (o : Observations w d level obs) :
    Summable (worst w F d obs) :=
  Summable.of_nonneg_of_le (e.worst_nonneg o) (e.worst_le o)
    (envelope_summable o.positive e.summable)

theorem Expansion.total_worst (e : Expansion w F d b a) (o : Observations w d level obs) :
    ∑' h, worst w F d obs h ≤ 2 * ∑' i, |a i| := by
  rw [← envelope_total o.positive e.summable]
  exact (e.summable_worst o).tsum_le_tsum (e.worst_le o) (envelope_summable o.positive e.summable)

/-- The monotone majorant works even without nesting of the tests. -/
theorem Expansion.decay_worst (e : Expansion w F d b a) (o : Observations w d level obs) :
    Tendsto (fun h : ℕ => ((h : ℝ) + 1) * worst w F d obs h) atTop (𝓝 0) := by
  have ht := decay (envelope_summable o.positive e.summable)
    (envelope_nonneg level a) (envelope_antitone o.positive e.summable)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun h => mul_nonneg (by positivity) (e.worst_nonneg o h)
  · exact fun h => mul_le_mul_of_nonneg_left (e.worst_le o h) (by positivity)

theorem Chart.resolution_of_abundant (p : Chart w F d C)
    (hd : Abundant d) (o : Observations w d level obs) :
    Summable (worst w F d obs) ∧ (∑' h, worst w F d obs h) ≤ 2 * C ∧
      Tendsto (fun h : ℕ => ((h : ℝ) + 1) * worst w F d obs h) atTop (𝓝 0) := by
  obtain ⟨_, _, e, hc⟩ := p.expansion_of_abundant hd
  exact ⟨e.summable_worst o, (e.total_worst o).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num)), e.decay_worst o⟩

theorem Chart.resolution (p : Chart w F d C) (hd : Unbounded d) (o : Observations w d level obs) :
    Summable (worst w F d obs) ∧ (∑' h, worst w F d obs h) ≤ 2 * C ∧
      Tendsto (fun h : ℕ => ((h : ℝ) + 1) * worst w F d obs h) atTop (𝓝 0) :=
  p.resolution_of_abundant hd.abundant o

end PhasePrices.Weyr
