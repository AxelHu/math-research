module

public import PriceCore.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! From coherent broadcast of equal-price outcomes to arbitrary instruments. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Law

variable {ι : Type*} [Fintype ι]


/-- The price of k equally priced branches after broadcasting the index
is bounded by the input price plus W log k. Branches have been scaled
to squared price 1/n. Zero counts are allowed. -/
def EqualBranches (W lam p : ℝ) (x : ι → ℝ) : Prop :=
  ∀ (n : ℕ) (k : ι → ℕ), 0 < n → (∀ i, k i ≤ (n:ℝ) * x i) →
    0 < ∑ i, k i →
    (W+lam/2) * log (∑ i, k i : ℕ) - lam/2 * log n ≤
      p + W * log (∑ i, k i : ℕ)

/-- For fixed spacing 1/n, all integer counts up to n*x can be realized
by a sub-instrument. The charge W for broadcasting cancels. -/
theorem EqualBranches.count {W lam p : ℝ} {x : ι → ℝ} (h : EqualBranches W lam p x)
    (hl : 0 < lam) {n : ℕ} (k : ι → ℕ) (hn : 0 < n)
    (hk : ∀ i, k i ≤ (n:ℝ) * x i) :
    ((∑ i, k i : ℕ) : ℝ) ≤ n * exp (2*p/lam) := by
  rcases Nat.eq_zero_or_pos (∑ i, k i) with he|he
  · rw [he,Nat.cast_zero]
    positivity
  have hp := h n k hn hk he
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have he' : (0:ℝ) < (∑ i, k i : ℕ) := Nat.cast_pos.mpr he
  rw [← div_le_iff₀' hn', ← log_le_iff_le_exp (div_pos he' hn'),log_div he'.ne' hn'.ne',
    le_div_iff₀ hl]
  linarith

/-- Strong monotonicity of exp(2p/lam) under a finite local instrument.
On unnormalized branch tensors x already includes the Born weight. -/
theorem EqualBranches.strong {W lam p : ℝ} {x : ι → ℝ} (h : EqualBranches W lam p x)
    (hl : 0 < lam) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i) ≤ exp (2*p/lam) := by
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card ι : ℝ) /
    ((∑ i, x i) - exp (2*p/lam)))
  have hd := sub_pos.mpr bad
  have hp : 0 < n := Nat.cast_pos.mp ((div_nonneg (Nat.cast_nonneg _) hd.le).trans_lt hn)
  rw [div_lt_iff₀ hd] at hn
  let k := fun i => ⌊(n:ℝ) * x i⌋₊
  have h₁ := h.count hl k hp (fun i => Nat.floor_le
    (mul_nonneg (Nat.cast_nonneg _) (hx i)))
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (Nat.lt_floor_add_one ((n:ℝ) * x i)).le
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at h₂
  rw [Nat.cast_sum] at h₁
  unfold k at h₁
  linarith

end Law
end PhasePrices
