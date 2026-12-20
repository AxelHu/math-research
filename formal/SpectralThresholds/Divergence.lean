import SpectralThresholds.Envelope

/-! Summability of weighted dyadic bounds is equivalent to summability of
their weighted decrements whenever weights at least double each step. -/

noncomputable section
namespace SpectralThresholds
open Finset Filter
open scoped Topology

variable {s a : ℕ → ℝ}

theorem weighted_drops (hs : DecreasingFromOne s) (hn : ∀ n, 0 ≤ s n)
    (h0 : Tendsto s atTop (𝓝 0)) (ha : ∀ j, 0 ≤ a j)
    (hd : ∀ j, 2 * a j ≤ a (j+1)) :
    Summable (fun j => a j * drop s j) ↔ Summable (fun j => a j * s (2^j)) := by
  let e := fun j => a j * drop s j
  let v := fun j => a j * s (2^j)
  have he (j) : 0 ≤ e j := mul_nonneg (ha j) (drop_nonneg hs j)
  have hv (j) : 0 ≤ v j := mul_nonneg (ha j) (hn _)
  have mono : Monotone a := monotone_nat_of_le_succ fun j => by linarith [ha j, hd j]
  constructor
  · intro hsum
    change Summable e at hsum
    have htail (n : ℕ) : v n ≤ ∑' i : ℕ, e (i+n) := by
      have hh := (tail_drops hs h0 n).mul_left (a n)
      rw [show v n = _ from hh.tsum_eq.symm]
      apply hh.summable.tsum_le_tsum _ ((summable_nat_add_iff n).mpr hsum)
      exact fun i => mul_le_mul_of_nonneg_right
        (mono (Nat.le_add_left n i)) (drop_nonneg hs _)
    have prefix_le (n) :
        ∑ i ∈ range n, v i ≤ 2 * ∑ i ∈ range n, e i + v n := by
      induction n with
      | zero => simpa using hv 0
      | succ n ih =>
        rw [sum_range_succ, sum_range_succ]
        have hstep : 2 * v n ≤ 2 * e n + v (n+1) := by
          unfold v e drop
          linarith only [mul_le_mul_of_nonneg_right (hd n) (hn (2^(n+1)))]
        linarith only [ih,hstep]
    apply summable_of_sum_range_le (c := 2 * ∑' i, e i) hv
    intro n
    have hx := hsum.sum_add_tsum_nat_add n
    linarith only [hx, prefix_le n, htail n, hv n]
  · intro hsum
    apply hsum.of_nonneg_of_le he
    intro n
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hn _)) (ha n)

theorem ordinary_drops (hs : DecreasingFromOne s) (hn : ∀ n, 0 ≤ s n)
    (h0 : Tendsto s atTop (𝓝 0)) :
    Summable (fun j => (2 : ℝ)^j * drop s j) ↔ Summable s := by
  refine (weighted_drops hs hn h0 (fun _ => by positivity) ?_).trans
    (summable_condensed_iff_of_nonneg hn hs)
  intro j
  rw [pow_succ']

end SpectralThresholds
