import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology

namespace SmoothDissonance.GeometricSeries

/-- The polynomial factor is evaluated at `n+1`, including the zeroth term. -/
private theorem shifted_geometric (k : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1)^k * q^n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hq])
  have hs := (h.comp_injective Nat.succ_injective).mul_right q⁻¹
  convert hs using 1
  ext n
  simp [Function.comp_apply, pow_succ q, mul_assoc, hq.ne']

/-- One explicit rate, independent of the polynomial degree and the constant. -/
theorem weighted_summable {E : ℕ → ℝ} {C r : ℝ} (k : ℕ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1) (hE : ∀ n, 0 ≤ E n)
    (henv : ∀ n : ℕ, E n ≤ C * ((n : ℝ) + 1)^k * r^n) :
    0 < -Real.log ((1+r)/2) ∧
    Summable (fun n : ℕ ↦ Real.exp ((-Real.log ((1+r)/2)) * n) * E n) := by
  let q := (1+r)/2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hrq : q⁻¹*r ≤ q := by
    rw [← div_eq_inv_mul, div_le_iff₀ hq]
    dsimp [q]
    nlinarith [sq_nonneg (1-r)]
  have h := (shifted_geometric k hq hq1).mul_left C
  refine ⟨neg_pos.mpr (Real.log_neg hq hq1), h.of_nonneg_of_le ?_ ?_⟩
  · exact fun n ↦ mul_nonneg (Real.exp_pos _).le (hE n)
  · intro n
    calc
      Real.exp (-Real.log q * n) * E n
          ≤ Real.exp (-Real.log q * n) * (C * ((n : ℝ)+1)^k * r^n) :=
            mul_le_mul_of_nonneg_left (henv n) (Real.exp_pos _).le
      _ = C * (((n : ℝ)+1)^k * (q⁻¹*r)^n) := by
        rw [mul_comm (-Real.log q), Real.exp_nat_mul, Real.exp_neg, Real.exp_log hq, mul_pow]
        ring
      _ ≤ C * (((n : ℝ)+1)^k * q^n) := by
        gcongr

/-- A positive exponential moment controls the unweighted tail, with its own total
as the prefactor. No tail is interpreted using a nonsummable `tsum`. -/
theorem tail_of_weighted {E : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hE : ∀ n, 0 ≤ E n)
    (hW : Summable (fun n : ℕ ↦ Real.exp (δ * n) * E n)) :
    Summable E ∧ ∀ N : ℕ,
      (∑' j : ℕ, E (N+j)) ≤ (∑' n : ℕ, Real.exp (δ * n) * E n) * Real.exp (-δ * N) := by
  let W (n : ℕ) := Real.exp (δ * n) * E n
  have hw0 (n : ℕ) : 0 ≤ W n := mul_nonneg (Real.exp_pos _).le (hE n)
  have he : Summable E := hW.of_nonneg_of_le hE fun n ↦ by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.one_le_exp (by positivity : 0 ≤ δ * (n : ℝ))) (hE n)
  refine ⟨he, fun N ↦ ?_⟩
  have hi : Function.Injective (fun j : ℕ ↦ N+j) := add_right_injective N
  have hshift : Summable (fun j : ℕ ↦ W (N+j)) := hW.comp_injective hi
  have htotal : (∑' j : ℕ, W (N+j)) ≤ ∑' n, W n := tsum_comp_le_tsum_of_inj hW hw0 hi
  have hcomp (j : ℕ) : E (N+j) ≤ W (N+j) * Real.exp (-δ * N) := by
    calc
      E (N+j) = E (N+j) * 1 := (mul_one _).symm
      _ ≤ E (N+j) * Real.exp (δ*j) := mul_le_mul_of_nonneg_left
          (Real.one_le_exp (by positivity)) (hE _)
      _ = W (N+j) * Real.exp (-δ*N) := by
        dsimp [W]
        rw [mul_right_comm, ← Real.exp_add, Nat.cast_add]
        ring_nf
  calc
    (∑' j : ℕ, E (N+j)) ≤ ∑' j : ℕ, W (N+j)*Real.exp (-δ*N) :=
      (he.comp_injective hi).tsum_le_tsum hcomp (hshift.mul_right _)
    _ = (∑' j : ℕ, W (N+j)) * Real.exp (-δ*N) := tsum_mul_right
    _ ≤ (∑' n, W n) * Real.exp (-δ*N) :=
      mul_le_mul_of_nonneg_right htotal (Real.exp_pos _).le

/-- The two conclusions hold for the same rate and for every tail, including
the complete sum `N=0`. -/
theorem supercritical {E : ℕ → ℝ} {C r : ℝ} (k : ℕ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1) (hE : ∀ n, 0 ≤ E n)
    (henv : ∀ n : ℕ, E n ≤ C * ((n : ℝ)+1)^k * r^n) :
    ∃ δ : ℝ, 0 < δ ∧ Summable (fun n : ℕ ↦ Real.exp (δ*n) * E n) ∧
      Summable E ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ,
        (∑' j : ℕ, E (N+j)) ≤ D * Real.exp (-δ*N) := by
  obtain ⟨hδ, hw⟩ := weighted_summable k hC hr hr1 hE henv
  obtain ⟨hs, ht⟩ := tail_of_weighted hδ.le hE hw
  exact ⟨_, hδ, hw, hs, _, tsum_nonneg (fun n ↦ mul_nonneg (Real.exp_pos _).le (hE n)), ht⟩

/-- Summably controlled consecutive increments converge in any complete normed commutative
additive group; the error is bounded by the absolute tail from exactly `N`.
Nonnegativity of `E` already follows from the increment bound. -/
theorem limit_of_summable_increments {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {a : ℕ → G} {E : ℕ → ℝ} (hs : Summable E)
    (hstep : ∀ n : ℕ, ‖a (n+1) - a n‖ ≤ E n) :
    ∃ L : G, Tendsto a atTop (𝓝 L) ∧
      ∀ N : ℕ, ‖a N - L‖ ≤ ∑' j : ℕ, E (N+j) := by
  have hd (n : ℕ) : dist (a n) (a n.succ) ≤ E n := by
    rw [dist_comm, dist_eq_norm]
    exact hstep n
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable E hd hs)
  refine ⟨L, hL, fun N ↦ ?_⟩
  simpa only [dist_eq_norm] using dist_le_tsum_of_dist_le_of_tendsto E hd hs hL N

end SmoothDissonance.GeometricSeries
