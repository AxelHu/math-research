import DependentRotations.Amplify

/-!
Transfer the iterated projection estimate to a nearby family. The input
can come from a bound for convergence to an intersection projection, but
neither a common probability space nor any independence is needed here.
-/

noncomputable section
namespace DependentRotations
open Finset

variable {E : Type*} [NormedAddCommGroup E]

theorem increment_comparison {y₀ y₁ z₀ z₁ : E} {r : ℝ}
    (h₀ : ‖y₀-z₀‖ ≤ r) (h₁ : ‖y₁-z₁‖ ≤ r) :
    ‖y₁-y₀‖^2 ≤ 2 * ‖z₁-z₀‖^2 + 8*r^2 := by
  have h : ‖y₁-y₀‖ ≤ ‖z₁-z₀‖ + 2*r := by
    have ht := dist_triangle y₁ z₁ y₀
    have ht' := dist_triangle z₁ z₀ y₀
    simp only [dist_eq_norm] at ht ht'
    rw [norm_sub_rev z₀ y₀] at ht'
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖z₁-z₀‖ - 2*r)]

theorem adjacent_comparison {x y : ℕ → E} {r B : ℝ} {N : ℕ}
    (hclose : ∀ i ≤ N, ‖y i - x i‖ ≤ r)
    (hx : ∑ i ∈ range N, ‖x (i+1)-x i‖^2 ≤ B) :
    ∑ i ∈ range N, ‖y (i+1)-y i‖^2 ≤ 2*B + 8*N*r^2 := by
  calc
    _ ≤ ∑ i ∈ range N, (2 * ‖x (i+1)-x i‖^2 + 8*r^2) := by
      refine sum_le_sum ?_
      intro i hi
      have h := mem_range.mp hi
      exact increment_comparison (hclose i h.le) (hclose (i+1) h)
    _ = 2 * (∑ i ∈ range N, ‖x (i+1)-x i‖^2) + 8*N*r^2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by linarith only [hx]

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E]
variable {P Q : ℕ → E →L[𝕜] E} {N k : ℕ} {D ρ : ℝ} {y : ℕ → E} {v : E}

theorem Chain.approx_sum (hp : Chain N P) (hq : Chain N Q)
    (hD : variationFactor N ≤ D)
    (hclose : ∀ i ≤ N, ‖y i - ((P i * Q i)^k) v‖ ≤ ρ^k * ‖v‖) :
    ∑ i ∈ range N, ‖y (i+1)-y i‖^2 ≤
      (2*D^(4*k) + 8*N*ρ^(2*k))*‖v‖^2 := by
  refine (adjacent_comparison (x := fun i => ((P i * Q i)^k) v)
    hclose (hp.adjacent_pow hq hD k v)).trans ?_
  rw [Nat.mul_comm 2 k, pow_mul ρ, mul_pow]
  exact le_of_eq (by ring)

theorem Chain.approx_mean (hp : Chain N P) (hq : Chain N Q) (hN : 0 < N)
    (hD : variationFactor N ≤ D)
    (hclose : ∀ i ≤ N, ‖y i - ((P i * Q i)^k) v‖ ≤ ρ^k * ‖v‖) :
    (∑ i ∈ range N, ‖y (i+1)-y i‖^2) / N ≤
      (2*D^(4*k)/N + 8*ρ^(2*k))*‖v‖^2 := by
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hpos]
  refine (hp.approx_sum hq hD hclose).trans ?_
  rw [mul_right_comm (_ / _ + _) _ (N : ℝ), add_mul (_ / _) _ (N : ℝ),
    div_mul_cancel₀ _ hpos.ne']
  exact le_of_eq (by ring)

end DependentRotations
