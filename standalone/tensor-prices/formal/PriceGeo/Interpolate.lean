module

public import PriceGeo.Inventory

/-! Cancelling the frequency of a common label by interpolation. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Geometry




/-- The second estimate is a conditional joint projection estimate raised
to the (m-1)st power. Here y is the product of the m relative ranks.
The two exponents together eliminate the probability p exactly. -/
theorem interpolate_type {m : ℕ} (hm : 1 ≤ m) {p u b y : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hb : u ≤ b)
    (hj : p ^ m * u ^ (2*(m-1)) ≤ y) :
    (√p * u) ^ (2*m) ≤ b^2 * y := by
  have h₁ := pow_le_pow_left₀ hu hb 2
  have h₂ : 0 ≤ p ^ m * u ^ (2*(m-1)) := by positivity
  calc
    _ = u^2 * (p^m * u^(2*(m-1))) := by
      rw [mul_pow, pow_mul (√p), sq_sqrt hp]
      conv_lhs =>
        rhs
        rw [show 2*m = 2 + 2*(m-1) by omega,pow_add]
      ring
    _ ≤ _ := mul_le_mul h₁ hj h₂ (sq_nonneg _)

/-- Comparison on the log scale for a nonempty type. -/
theorem log_interpolate {m : ℕ} (hm : 1 ≤ m) {p u b y : ℝ}
    (hp : 0 < p) (hu : 0 < u) (hb : u ≤ b)
    (hj : p ^ m * u ^ (2*(m-1)) ≤ y) :
    m * log (√p * u) ≤ log b + log y / 2 := by
  have hb' := hu.trans_le hb
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hj
  have hi := interpolate_type hm hp.le hu.le hb hj
  have hl := log_le_log (by positivity) hi
  rw [log_pow, log_mul (by positivity) hy.ne',log_pow,Nat.cast_mul,Nat.cast_ofNat] at hl
  linarith

/-- Find one nonzero summand in a finite expansion. Bounds are expressed
as sums of logarithms so neither phases nor cardinalities enter the limit. -/
theorem large_term {ι : Type*} (s : Finset ι) (f : ι → ℂ) {t : ℝ}
    (hv : exp t ≤ ‖∑ i ∈ s, f i‖) :
    ∃ i ∈ s, 0 < ‖f i‖ ∧ t ≤ log s.card + log ‖f i‖ := by
  have hn : s.Nonempty := by
    by_contra! he
    simp [he] at hv
    exact (exp_pos t).not_ge hv
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun i => ‖f i‖) hn
  have hle := (hv.trans (norm_sum_le s f)).trans
    (s.sum_le_card_nsmul _ _ hmax)
  rw [nsmul_eq_mul] at hle
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  have hf : 0 < ‖f i‖ := pos_of_mul_pos_right ((exp_pos _).trans_le hle) hc.le
  refine ⟨i,hi,hf,?_⟩
  rw [← log_mul hc.ne' hf.ne']
  exact (le_log_iff_exp_le (by positivity)).mpr hle

end Geometry
end PhasePrices
