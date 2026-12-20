import EntropyTangents.Fiber
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite entropy identities, convexity of prefix deficits, and
the normalization of the near-Haar remainder. -/

noncomputable section

namespace EntropyTangents

open Finset

theorem xlog_product {x y : ℝ} :
    x*y*Real.log (x*y) = y*(x*Real.log x) + x*(y*Real.log y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_mul hx hy]
  ring

/-- The chain identity includes zero rows and zero columns. -/
theorem entropy_chain {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (π : ι → κ → ℝ)
    (hn : ∀ i ∈ s, ∑ j ∈ t, π i j = 1) :
    (∑ i ∈ s, ∑ j ∈ t, w i * π i j * Real.log (w i * π i j)) =
      (∑ i ∈ s, w i * Real.log (w i)) +
      ∑ i ∈ s, w i * ∑ j ∈ t, π i j * Real.log (π i j) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [xlog_product (x := w i)]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, hn i hi, one_mul]

/-- The mean increment of a convex sequence on a prefix is bounded by
the mean increment on the whole interval, without a division convention. -/
theorem convex_prefix (K : ℕ → ℝ)
    (hd : Monotone fun i => K (i+1) - K i) (n c b : ℕ) :
    ((c+b : ℕ) : ℝ) * (K (n+c) - K n) ≤
      (c:ℝ) * (K (n+c+b) - K n) := by
  let g (m : ℕ) := K (m+1) - K m
  have hs (x k : ℕ) : ∑ i ∈ range k, g (x+i) = K (x+k) - K x := by
    simpa [g, add_assoc] using sum_range_sub (fun i => K (x+i)) k
  have hleft : K (n+c) - K n ≤ (c:ℝ) * g (n+c) := by
    rw [← hs]
    have he : (c:ℝ) * g (n+c) = ∑ _i ∈ range c, g (n+c) := by simp
    rw [he]
    exact sum_le_sum fun i hi => hd (Nat.add_le_add_left (mem_range.mp hi).le n)
  have hright : (b:ℝ) * g (n+c) ≤ K (n+c+b) - K (n+c) := by
    rw [← hs]
    have he : (b:ℝ) * g (n+c) = ∑ _i ∈ range b, g (n+c) := by simp
    rw [he]
    exact sum_le_sum fun i _ => hd (Nat.le_add_right _ i)
  push_cast
  linarith [mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg (α := ℝ) c)]

theorem convex_cost (K : ℕ → ℝ)
    (hd : Monotone fun i => K (i+1) - K i) {n c N : ℕ}
    (hn : n < N) (hc : n+c ≤ N) :
    K (n+c) - K n ≤ c * ((K N - K n) / ((N:ℝ)-n)) := by
  have hh := convex_prefix K hd n c (N - (n+c))
  have hx : c + (N - (n+c)) = N - n := by omega
  rw [hx, Nat.add_sub_of_le hc, Nat.cast_sub hn.le] at hh
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hn))).mpr
    (by rwa [mul_comm])

theorem normalize_remainder {R H V C M d J t : ℝ}
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hd : 0 < d) (hJ : 0 < J) (ht : 0 < t)
    (hR : R ≤ 2 * (Real.sqrt H * Real.sqrt V) + M * H)
    (hcost : H ≤ C*d*t)
    (hvar : V ≤ C*(1/(d*J) + t/d^2)) :
    R/t ≤ 2*C*(1/Real.sqrt (t*J) + 1/Real.sqrt d) + M*C*d := by
  have hu : H*V ≤ (C*t)^2 * (1/(t*J) + 1/d) := by
    calc
      _ ≤ (C*d*t) * (C*(1/(d*J) + t/d^2)) :=
        mul_le_mul hcost hvar hV (by positivity)
      _ = _ := by field_simp
  have hv : Real.sqrt H * Real.sqrt V ≤
      C*t*(1/Real.sqrt (t*J) + 1/Real.sqrt d) := by
    rw [← Real.sqrt_mul hH]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, hu.trans ?_⟩
    rw [mul_pow (C*t) _ 2]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hsq (x : ℝ) (hx : 0 < x) : (1 / Real.sqrt x)^2 = 1 / x := by
      rw [div_pow, one_pow, Real.sq_sqrt hx.le]
    rw [add_sq, hsq _ (mul_pos ht hJ), hsq _ hd]
    linarith [show 0 ≤ 2 * (1 / Real.sqrt (t * J)) * (1 / Real.sqrt d) by positivity]
  apply (div_le_iff₀ ht).mpr
  linarith [mul_le_mul_of_nonneg_left hcost hM]

end EntropyTangents
