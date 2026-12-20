import SpectralThresholds.Best

/-! Dyadic decrements cover all ranks, including abrupt drops between powers. -/

noncomputable section
namespace SpectralThresholds
open Finset Filter
open scoped Topology

def drop (s : ℕ → ℝ) (k : ℕ) : ℝ := s (2^k) - s (2^(k+1))

variable {s : ℕ → ℝ}

/-- The value of s at zero is irrelevant. -/
def DecreasingFromOne (s : ℕ → ℝ) :=
  ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → s n ≤ s m

lemma drop_nonneg (hs : DecreasingFromOne s) (k : ℕ) : 0 ≤ drop s k :=
  sub_nonneg.mpr (hs (by positivity) (pow_le_pow_right₀ (by decide) k.le_succ))

theorem tail_drops (hs : DecreasingFromOne s) (h0 : Tendsto s atTop (𝓝 0)) (k : ℕ) :
    HasSum (fun i => drop s (i+k)) (s (2^k)) := by
  let f := fun n : ℕ => s (2^(n+k))
  have hf : Tendsto f atTop (𝓝 0) :=
    h0.comp ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)).comp
      (tendsto_add_atTop_nat k))
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => drop_nonneg hs (i+k))]
  have hd (i) : drop s (i+k) = f i - f (i+1) := by
    unfold drop f
    rw [Nat.add_right_comm i k 1]
  simp only [hd, sum_range_sub']
  have ht := (tendsto_const_nhds (x := f 0)).sub hf
  simpa [f] using ht

/-- A nonnegative profile bounded by each dyadic decrement gives the required
upper bound at every integer rank, starting at one. -/
theorem envelope_all_ranks {ε d : ℕ → ℝ}
    (hs : DecreasingFromOne s) (h0 : Tendsto s atTop (𝓝 0))
    (he : DecreasingFromOne ε) (hd : ∀ k, 0 ≤ d (k+1))
    (hcap : ∀ k, d (k+1) ≤ drop s (k+1))
    (herr : ∀ j : ℕ, ε (2^j) ≤ ∑' i : ℕ, d (i+(j+1))) :
    ∀ m : ℕ, 0 < m → ε m ≤ s m := by
  intro m hm
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hm (show (1:ℕ) < 2 by decide)
  have htt := tail_drops hs h0 (j+1)
  have ht (i : ℕ) : d (i+(j+1)) ≤ drop s (i+(j+1)) := by
    rw [← Nat.add_assoc]
    exact hcap _
  have hn (i : ℕ) : 0 ≤ d (i+(j+1)) := by
    rw [← Nat.add_assoc]
    exact hd _
  have hsum := htt.summable.of_nonneg_of_le hn ht
  calc
    ε m ≤ ε (2^j) := he (by positivity) hj
    _ ≤ ∑' i : ℕ, d (i+(j+1)) := herr j
    _ ≤ ∑' i : ℕ, drop s (i+(j+1)) := hsum.tsum_le_tsum ht htt.summable
    _ = s (2^(j+1)) := htt.tsum_eq
    _ ≤ s m := hs hm hj'.le

end SpectralThresholds
