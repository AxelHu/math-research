import EntropySlopes.VisitCount

/-!
# Summing visits with their actual relative masses

A finite layer sum is sufficient even for arbitrarily small positive masses.
No common lower bound on the positive probabilities is used.
-/

open Finset

noncomputable section

namespace EntropySlopes

private theorem layer_upper (x : ℝ) (hx : x ≤ 1) (N : ℕ) :
    x ≤ (1/2:ℝ)^N + ∑ l ∈ range N,
      (if (1/2:ℝ)^(l+1) < x then (1/2:ℝ)^l else 0) := by
  induction N with
  | zero => simpa using hx
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : (1/2:ℝ)^(n+1) < x
    · rw [if_pos h]
      have hnn : 0 ≤ (1/2:ℝ)^(n+1) := by positivity
      linarith
    · rw [if_neg h, add_zero]
      apply (le_of_not_gt h).trans
      apply le_add_of_nonneg_right
      apply sum_nonneg
      intro i _
      split <;> positivity

/-- A geometric tail with a linearly growing layer count. -/
theorem geometric_linear_upper (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) :
    ∑ i ∈ range N, (1/2:ℝ)^i * (a + b * i) ≤ 2*a + 2*b := by
  have h (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i * (a + b*i) =
      2*a + 2*b - (1/2:ℝ)^n * (2*a + 2*b + 2*b*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ, Nat.cast_succ]
      ring
  rw [h]
  apply sub_le_self
  positivity

theorem Approximation.visit_sum {T : Finset ℕ} {H ρ : ℕ → ℝ} {b : ℕ}
    {s δ a e u : ℝ} (A : Approximation T H b e)
    (hδ : 0 ≤ δ) (hg : Gap s δ) (he : 0 ≤ e) (hu : 0 ≤ u)
    (hm : ∀ i ∈ T, ρ i ≤ 1)
    (lo : ∀ i ∈ T, s * i + a - u ≤ H i)
    (hi : ∀ i ∈ T, ∀ l : ℕ, (1/2:ℝ)^(l+1) < ρ i →
      H i ≤ s * i + a + u + (l + 1 : ℕ)) :
    δ * ∑ i ∈ T, ρ i ≤ (b : ℝ) * (4*(u+e) + 8 + 2*δ) := by
  let hit (l : ℕ) := T.filter fun i => (1/2:ℝ)^(l+1) < ρ i
  have hc (l : ℕ) : δ * (hit l).card ≤ (b : ℝ) * (2*(u+e) + 2 + δ) + (2*b:ℝ)*l := by
    have h := A.count (a := a) hδ hg he (u := u + ((l+1 : ℕ) : ℝ)) (by positivity)
      (hit l) (filter_subset _ _) (by
        intro i hi'
        obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi'
        have hupp := hi i hi₁ l hi₂
        have hlow := lo i hi₁
        have hnn : (0 : ℝ) ≤ (l+1 : ℕ) := by positivity
        apply abs_le.mpr
        constructor <;> linarith)
    rw [Nat.cast_succ] at h
    exact h.trans_eq (by ring)
  have ht (N : ℕ) : ∑ i ∈ T, ρ i ≤
      T.card * (1/2:ℝ)^N + ∑ l ∈ range N, (1/2:ℝ)^l * (hit l).card := by
    refine (sum_le_sum (fun i hi' => layer_upper (ρ i) (hm i hi') N)).trans_eq ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
    congr 1
    apply sum_congr rfl
    intro l _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < ε / (δ*T.card+1) by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  have hsmall := (lt_div_iff₀ (by positivity : (0:ℝ) < δ*T.card+1)).mp hN
  have htail : δ * (T.card * (1/2:ℝ)^N) ≤ ε := by
    have hn : (0:ℝ) ≤ (1/2:ℝ)^N := by positivity
    linarith
  have hmain : δ * (∑ l ∈ range N, (1/2:ℝ)^l * (hit l).card) ≤
      (b : ℝ) * (4*(u+e) + 8 + 2*δ) := by
    rw [mul_sum]
    refine le_trans ?_ ((geometric_linear_upper ((b : ℝ)*(2*(u+e)+2+δ))
      (2*b) (by positivity) (by positivity) N).trans_eq (by ring))
    apply sum_le_sum
    intro l _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc l) (by positivity)
  exact (mul_le_mul_of_nonneg_left (ht N) hδ).trans (by
    rw [mul_add]
    linarith)

end EntropySlopes
