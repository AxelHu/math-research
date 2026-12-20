import DeathKernels.Mass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A stochastic matrix commuting at one positive time cannot move up.
This implication starts from the actual countable matrix identity. -/

noncomputable section
namespace DeathKernels

open Finset

structure Stochastic (K : Kernel) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  mass : ∀ i, HasSum (K i) 1

def CommutesViaSums (P K : Kernel) : Prop :=
  ∀ i j, (∑' k, P i k * K k j) = ∑' k, K i k * P k j

variable {P K : Kernel}

theorem Stochastic.bound (h : Stochastic K) (i j : ℕ) : K i j ≤ 1 := by
  have e := (h.mass i).summable.sum_le_tsum {j} (fun k _ => h.nonneg i k)
  simpa only [sum_singleton, (h.mass i).tsum_eq] using e

theorem Stochastic.entry_summable (h : Stochastic K) (g : Stochastic P) (i j : ℕ) :
    Summable (fun k => K i k * P k j) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (h.nonneg _ _) (g.nonneg _ _))
    (fun k => ?_) (h.mass i).summable
  exact mul_le_of_le_one_right (h.nonneg i k) (g.bound k j)

theorem Lower.tsum_mul (h : Lower P) (K : Kernel) (i j : ℕ) :
    (∑' k, P i k * K k j) = DeathKernels.mul P K i j := by
  apply tsum_eq_sum
  intro k hk
  simp only [mem_range] at hk
  rw [h (show i < k by omega), zero_mul]

theorem stochastic_iff (h : Lower K) :
    Stochastic K ↔ (∀ i j, 0 ≤ K i j) ∧ ∀ n, rowMass K n = 1 := by
  have hsum (n : ℕ) : HasSum (K n) (rowMass K n) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp only [mem_range] at hj
    exact h (by omega)
  exact ⟨fun g => ⟨g.nonneg, fun i => (hsum i).unique (g.mass i)⟩,
    fun g => ⟨g.1, fun i => g.2 i ▸ hsum i⟩⟩

theorem lower_of_commutes (hp : Lower P) (hs : Stochastic P)
    (hpos : ∀ i j, j < i → 0 < P i j) (hk : Stochastic K) (he : CommutesViaSums P K) :
    Lower K := by
  intro i
  induction i using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    have left : mul P K n n = P n n * K n n := by
      unfold mul
      apply sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))
      intro k hkn hne
      have hk' := mem_range.mp hkn
      have hl : k < n := by omega
      rw [ih k hl hl, mul_zero]
    have eq := he n n
    rw [hp.tsum_mul, left, mul_comm] at eq
    have hb := (hk.entry_summable hs n n).sum_le_tsum {n,j}
      (fun k _ => mul_nonneg (hk.nonneg _ _) (hs.nonneg _ _))
    rw [← eq, sum_pair hj.ne] at hb
    by_contra hn
    have h := mul_pos (lt_of_le_of_ne (hk.nonneg n j) (Ne.symm hn)) (hpos j n hj)
    linarith only [hb, h]

theorem via_sums_iff (hp : Lower P) (hk : Lower K) :
    CommutesViaSums P K ↔ Commutes P K := by
  simp only [CommutesViaSums, hp.tsum_mul, hk.tsum_mul]
  exact ⟨fun h => funext fun i => funext (h i), fun h i j => h.at_entry i j⟩

end DeathKernels
