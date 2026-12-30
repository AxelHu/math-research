module

public import PriceWeyr.Slope

/-!
# The dimension and ℓ¹ decomposition

We state the result for an arbitrary additive family with a Weyr chart.
The bound on the sum of absolute values is exactly the given bound on
the equal-dimension kernel. Uniqueness does not require the same bound
for the two expansions.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

variable {ι M : Type*} [AddCommMonoid M]
variable {w : M →+ (ι →₀ ℤ)} {F : M →+ ℝ} {d : ι → ℕ} {C : ℝ}

/-- A real slope and an absolutely summable correction. -/
structure Expansion (w : M →+ (ι →₀ ℤ)) (F : M →+ ℝ)
    (d : ι → ℕ) (b : ℝ) (a : ι → ℝ) : Prop where
  summable : Summable (fun i => |a i|)
  formula (x : M) : F x = b * pair (degree d) (w x) + pair a (w x)

theorem Chart.expansion_of_abundant (h : Chart w F d C) (hd : Abundant d) :
    ∃ b a, Expansion w F d b a ∧ ∑' i, |a i| ≤ C := by
  obtain ⟨p, hp, hw⟩ := h.coordinates
  obtain ⟨b, hb⟩ := hp.slope_of_abundant hd
  let a (i : ι) := p i - b * (d i : ℝ)
  have ha : (0 : ι → ℝ) ≤ fun i => |a i| := fun _ => abs_nonneg _
  refine ⟨b, a, ⟨summable_of_sum_le ha hb, ?_⟩, Real.tsum_le_of_sum_le ha hb⟩
  intro x
  rw [hw x]
  apply pair_split
  intro i
  unfold a degree
  ring

theorem Chart.expansion (h : Chart w F d C) (hd : Unbounded d) :
    ∃ b a, Expansion w F d b a ∧ ∑' i, |a i| ≤ C :=
  h.expansion_of_abundant hd.abundant

variable {a a' : ι → ℝ} {b b' : ℝ}

theorem Expansion.difference (h : Expansion w F d b a) (x y : M) :
    F x - F y = b * pair (degree d) (w x - w y) + pair a (w x - w y) := by
  rw [h.formula, h.formula, map_sub, map_sub]
  ring

theorem Expansion.on_single (h : Expansion w F d b a) {x y : M} {i : ι}
    (hxy : w x - w y = Finsupp.single i 1) :
    F x - F y = b * (d i : ℝ) + a i := by
  rw [h.difference, hxy]
  simp [degree]

theorem Expansion.unique_of_abundant (h : Expansion w F d b a) (h' : Expansion w F d b' a')
    (hd : Abundant d) (span : ∀ i, ∃ x y, w x - w y = Finsupp.single i 1) :
    b = b' ∧ a = a' := by
  have hcoord (i : ι) : (b - b') * (d i : ℝ) = a' i - a i := by
    obtain ⟨x, y, hxy⟩ := span i
    rw [sub_mul]
    linarith [h.on_single hxy, h'.on_single hxy]
  have hbb : b = b' := by
    by_contra hne
    have hpos : 0 < |b - b'| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨s,hs⟩ := hd (((∑' j, |a' j|) + ∑' j, |a j|) / |b - b'|)
    apply ((div_lt_iff₀ hpos).mp hs).not_ge
    have hi : ∑ i ∈ s, (d i : ℝ) * |b - b'| ≤ ∑ i ∈ s, (|a' i| + |a i|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm, ← abs_of_nonneg (show (0 : ℝ) ≤ d i from Nat.cast_nonneg _),
        ← abs_mul, hcoord]
      exact abs_sub _ _
    rw [← Finset.sum_mul, Finset.sum_add_distrib] at hi
    exact hi.trans (add_le_add (h'.summable.sum_le_tsum s (fun _ _ => abs_nonneg _))
      (h.summable.sum_le_tsum s (fun _ _ => abs_nonneg _)))
  refine ⟨hbb, funext fun i => ?_⟩
  simpa only [hbb, sub_self, zero_mul, eq_comm, sub_eq_zero] using hcoord i

theorem Expansion.unique (h : Expansion w F d b a) (h' : Expansion w F d b' a')
    (hd : Unbounded d) (span : ∀ i, ∃ x y, w x - w y = Finsupp.single i 1) :
    b = b' ∧ a = a' := h.unique_of_abundant h' hd.abundant span

/-- An additive price controlled on equal dimensions has a unique
expansion on the original family, even with bounded positive weights. -/
theorem Chart.unique_of_abundant (h : Chart w F d C) (hd : Abundant d) :
    ∃! data : ℝ × (ι → ℝ), Expansion w F d data.1 data.2 ∧ ∑' i, |data.2 i| ≤ C := by
  obtain ⟨b, a, hba, hnorm⟩ := h.expansion_of_abundant hd
  refine ⟨(b, a), ⟨hba, hnorm⟩, fun data hdata => ?_⟩
  obtain ⟨h1,h2⟩ := hdata.1.unique_of_abundant hba hd h.span
  exact Prod.ext h1 h2

theorem Chart.existsUnique_expansion (h : Chart w F d C) (hd : Unbounded d) :
    ∃! data : ℝ × (ι → ℝ), Expansion w F d data.1 data.2 ∧ ∑' i, |data.2 i| ≤ C :=
  h.unique_of_abundant hd.abundant

end PhasePrices.Weyr
