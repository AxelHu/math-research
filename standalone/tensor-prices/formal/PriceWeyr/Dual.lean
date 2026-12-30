module

public import PriceWeyr.Expansion

/-!
# The dual estimates, including unequal sizes

These results concern additive prices on a model. Extending them to
multiplicative norms requires the separate extension theorem. A lower
distance estimate on a pair can be plugged into the last theorem.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr

variable {ι M : Type*} [AddCommMonoid M]

/-- The additive price with prescribed slope and correction. -/
def price (w : M →+ (ι →₀ ℤ)) (d : ι → ℕ) (b : ℝ) (a : ι → ℝ) : M →+ ℝ where
  toFun x := b * pair (degree d) (w x) + pair a (w x)
  map_zero' := by simp
  map_add' := by intros; simp only [map_add, mul_add]; ring

variable {w : M →+ (ι →₀ ℤ)} {F : M →+ ℝ} {d : ι → ℕ}
variable {b C B : ℝ} {a : ι → ℝ}

theorem price_expansion (w : M →+ (ι →₀ ℤ)) (d : ι → ℕ) (b : ℝ)
    (ha : Summable fun i => |a i|) : Expansion w (price w d b a) d b a :=
  ⟨ha, fun _ => rfl⟩

theorem pair_le (ha : Summable fun i => |a i|) (z : ι →₀ ℤ) (R : ℝ) (hR : 0 ≤ R)
    (hz : ∀ i, |(z i : ℝ)| ≤ R) : |pair a z| ≤ (∑' i, |a i|) * R := by
  rw [pair_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (ha.sum_le_tsum z.support (fun i _ => abs_nonneg _)) hR)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)

/-- The ℓ¹ bound is also sufficient, with no change in the constant. -/
theorem Expansion.chart (e : Expansion w F d b a)
    (span : ∀ i, ∃ x y, w x - w y = Finsupp.single i 1) (ha : ∑' i, |a i| ≤ C) :
    Chart w F d C := by
  refine ⟨span, fun x y hs R hR hz => ?_⟩
  rw [e.difference, map_sub, sub_eq_zero.mpr hs, mul_zero, zero_add]
  exact (pair_le e.summable _ R hR hz).trans (mul_le_mul_of_nonneg_right ha hR)

/-- On equal dimensions the optimal sup-norm bound is exactly the ℓ¹ norm.
The slope is unconstrained by this bound. -/
theorem Expansion.chart_iff_of_abundant (e : Expansion w F d b a) (hd : Abundant d)
    (span : ∀ i, ∃ x y, w x - w y = Finsupp.single i 1) :
    Chart w F d C ↔ ∑' i, |a i| ≤ C := by
  refine ⟨fun h => ?_, e.chart span⟩
  obtain ⟨_, _, e', hc⟩ := h.expansion_of_abundant hd
  rw [(e.unique_of_abundant e' hd span).2]
  exact hc

theorem Expansion.chart_iff (e : Expansion w F d b a) (hd : Unbounded d)
    (span : ∀ i, ∃ x y, w x - w y = Finsupp.single i 1) :
    Chart w F d C ↔ ∑' i, |a i| ≤ C := e.chart_iff_of_abundant hd.abundant span

/-- A bound on arbitrarily large objects with unit coordinate radius
controls the slope. One unbounded column length already suffices. -/
theorem Expansion.slope_le_of_large (e : Expansion w F d b a)
    (large : ∀ r : ℝ, ∃ x, r < pair (degree d) (w x) ∧ ∀ i, |(w x i : ℝ)| ≤ 1)
    (h : ∀ x, |F x| ≤ B * pair (degree d) (w x)) : |b| ≤ B := by
  by_contra! hlt
  have hp : 0 < |b| - B := sub_pos.mpr hlt
  let A := ∑' j, |a j|
  have ha : 0 ≤ A := tsum_nonneg fun i => abs_nonneg _
  obtain ⟨x, hx, hsize⟩ := large (A / (|b| - B))
  have hn := (div_nonneg ha hp.le).trans hx.le
  have hf := h x
  rw [e.formula] at hf
  have hi := (div_lt_iff₀ hp).mp hx
  have htri := abs_sub (b * pair (degree d) (w x) + pair a (w x)) (pair a (w x))
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg hn] at htri
  have hab : |pair a (w x)| ≤ A * 1 := pair_le e.summable _ 1 zero_le_one hsize
  linarith

theorem Expansion.slope_le (e : Expansion w F d b a)
    (single : ∀ r : ℝ, ∃ i x, r < (d i : ℝ) ∧ w x = Finsupp.single i 1)
    (h : ∀ x, |F x| ≤ B * pair (degree d) (w x)) : |b| ≤ B := by
  classical
  refine e.slope_le_of_large ?_ h
  intro r
  obtain ⟨i,x,hi,hx⟩ := single r
  refine ⟨x, by simpa [hx,degree] using hi, ?_⟩
  intro j
  by_cases he : i = j <;> simp [hx,he]

theorem Expansion.two_radii (e : Expansion w F d b a) (x y : M) (R : ℝ) (hR : 0 ≤ R)
    (hz : ∀ i, |((w x - w y) i : ℝ)| ≤ R) :
    |F x - F y| ≤ |b| * |pair (degree d) (w x) - pair (degree d) (w y)| +
      (∑' i, |a i|) * R := by
  rw [e.difference, map_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add le_rfl (pair_le e.summable _ R hR hz)

/-- An inner bound on the full dual ball from a rectangular distance
estimate, with K the loss in the equal-size comparison. -/
theorem Expansion.le_cost (e : Expansion w F d b a) {K : ℝ} (hK : 0 < K)
    (h1 : |b| + ∑' i, |a i| ≤ B) (h2 : K * ∑' i, |a i| ≤ B)
    (x y : M) (R : ℝ) (hR : 0 ≤ R) (hz : ∀ i, |((w x - w y) i : ℝ)| ≤ R)
    (D : ℝ) (hD : D = |pair (degree d) (w x) - pair (degree d) (w y)|)
    (cost : ℝ) (hc : B * (D + max (R - D) 0 / K) ≤ cost) : |F x - F y| ≤ cost := by
  have hd : 0 ≤ D := hD.symm ▸ abs_nonneg _
  have ha : 0 ≤ ∑' i, |a i| := tsum_nonneg fun _ => abs_nonneg _
  have hr := mul_le_mul_of_nonneg_left (le_max_left (R - D) 0) ha
  have hk : (∑' i, |a i|) * max (R - D) 0 ≤ B * (max (R - D) 0 / K) := by
    rw [← mul_div_assoc, le_div_iff₀ hK]
    rw [mul_comm _ K, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (le_max_right _ _)
  have hp := e.two_radii x y R hR hz
  rw [← hD] at hp
  refine hp.trans (le_trans ?_ hc)
  rw [mul_add]
  linarith [mul_le_mul_of_nonneg_right h1 hd]

end PhasePrices.Weyr
