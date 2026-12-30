module

public import PriceMerge.Induction
public import PriceMerge.Units
public import PriceMerge.Sharp

/-!
# Recovering weighted coefficients from one directed cost

`System.of_unit` takes the one-copy input bounds, directed subadditivity,
nonnegative integer homogeneity and monotonicity under adjacent merges.
`System.coefficients` applies to all positive even orders, and
`System.coefficients_four` uses the smaller initial range for orders
4k with k at least three. Both conclusions are weighted ℓ¹ estimates.
The reverse cost is a consequence of the estimate in one direction.

The combinatorial part `proper_of_merges` is also available without a
cost function. It takes the masses after actual merges, so it needs no
bounds on individual proper coefficients. Its factor
is m²/2 at size m. The stronger statement `proper_le_all_merges`
keeps the sum of the individual merge bounds. The factor for that sum
is sharp by `sharp_sum`. The uniform estimate has optimal quadratic
order by `uniform_lower_example`. The even-order hypothesis matters
as `odd_order_kernel` exhibits exact cancellation on an odd order.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset

variable {A : ℕ → Prop} {d L : ℕ → ℝ} {q : Cost} {m : ℕ}

theorem System.at_least_two (h : System A d L q) (r : ℕ) (hr : A r) : 2 ≤ r :=
  Nat.le_of_dvd (h.positive r hr) (even_iff_two_dvd.mp (h.even r hr))

/-- The weighted coefficient estimate for arbitrary positive even orders. -/
theorem System.coefficients (h : System A d L q) {z : Vec m} (hz : Supported A z) :
    ∑ S, d S.card * |(z S : ℝ)| ≤ constant 2 L m * q m z := by
  rw [← mass_eq h.d_nonneg]
  exact h.mass_le le_rfl h.at_least_two hz

/-- The orders used by the circular examples. -/
def Four (r : ℕ) : Prop := ∃ k : ℕ, 3 ≤ k ∧ r = 4*k

theorem Four.lower (r : ℕ) (h : Four r) : 12 ≤ r := by
  obtain ⟨k,hk,rfl⟩ := h
  omega

theorem Four.even (r : ℕ) (h : Four r) : Even r := by
  obtain ⟨k,_,rfl⟩ := h
  exact ⟨2*k,by omega⟩

/-- The constant for the 4k family starts with C₁₁ = 1. -/
theorem System.coefficients_four (h : System Four d L q) {z : Vec m} (hz : Supported Four z) :
    ∑ S, d S.card * |(z S : ℝ)| ≤ constant 12 L m * q m z := by
  rw [← mass_eq h.d_nonneg]
  exact h.mass_le (by decide) Four.lower hz

/-- In particular, even the reverse cost is controlled by the original
orientation. The constant starts at the given threshold. -/
theorem System.reverse (h : System A d L q) {first : ℕ} (hfirst : 2 ≤ first)
    (ha : ∀ r, A r → first ≤ r) {z : Vec m} (hz : Supported A z) :
    q m (-z) ≤ constant first L m * q m z :=
  (h.reverse_le hz).trans (h.mass_le hfirst ha hz)

/-- The full-set coefficient is the one needed by the separation event
at order m. A directed cost bound from any source can be substituted. -/
theorem System.full_coefficient (h : System A d L q) {first : ℕ} (hfirst : 2 ≤ first)
    (ha : ∀ r, A r → first ≤ r) {z : Vec m} (hz : Supported A z)
    {D : ℝ} (hD : q m z ≤ D) :
    d m * |(z univ : ℝ)| ≤ constant first L m * D := by
  have hw := weight_le_mass d z univ
  rw [weighted,card_univ,Fintype.card_fin,abs_mul,abs_of_nonneg (h.d_nonneg _)] at hw
  exact hw.trans ((h.mass_le hfirst ha hz).trans
    (mul_le_mul_of_nonneg_left hD (constant_nonneg h.L_nonneg _ _)))

end PhasePrices.Merge
