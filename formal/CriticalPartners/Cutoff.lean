import CriticalPartners.Sparse

/-! Restoring every finite prefix while retaining only finitely many
extra bits almost surely. Atom m represents a cutoff at m + 1. -/

noncomputable section

namespace CriticalPartners

open Filter Finset
open scoped Topology

def tailWeight (m : ℕ) : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹

def cutoff (m : ℕ) : ℝ := tailWeight m - tailWeight (m + 1)

theorem cutoff_nonneg (m : ℕ) : 0 ≤ cutoff m := by
  unfold cutoff tailWeight
  exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by norm_num))

theorem cutoff_tail (n : ℕ) :
    HasSum (fun i => cutoff (i + n)) (tailWeight n) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => cutoff_nonneg (i + n))]
  have hpart (k : ℕ) : ∑ i ∈ range k, cutoff (i+n) =
      tailWeight n - tailWeight (k+n) := by
    simpa only [cutoff, Nat.add_right_comm _ 1 n, zero_add] using
      (sum_range_sub' (fun i => tailWeight (i+n)) k)
  simp only [hpart]
  have hlim : Tendsto (fun k => tailWeight (k+n)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat n)))
  simpa only [sub_zero] using hlim.const_sub (tailWeight n)

theorem cutoff_total : HasSum cutoff 1 := by
  simpa [tailWeight] using cutoff_tail 0

/-- With all extra bits revealed through level n + 1, each allowed prefix
has its fair probability p. Arbitrary earlier cutoffs contribute nonnegatively. -/
theorem mixture_prefix {f : ℕ → ℝ} {n : ℕ} {p : ℝ}
    (h₀ : ∀ i, 0 ≤ f i) (hf : ∀ i ≥ n, f i = p) :
    p / ((n+1 : ℕ) : ℝ) ≤ ∑' i, cutoff i * f i := by
  have htail : HasSum (fun i => cutoff (i+n) * f (i+n)) (tailWeight n * p) := by
    simp_rw [hf _ (Nat.le_add_left n _)]
    exact (cutoff_tail n).mul_right p
  have ha := (hasSum_nat_add_iff (f := fun i => cutoff i * f i) n).mp htail
  rw [ha.tsum_eq]
  have hhead : 0 ≤ ∑ i ∈ range n, cutoff i * f i :=
    sum_nonneg (fun i _ => mul_nonneg (cutoff_nonneg i) (h₀ i))
  rw [div_eq_mul_inv, mul_comm]
  exact le_add_of_nonneg_right hhead

end CriticalPartners
