import DependentRotations.WeakFourth
import DependentRotations.Approximation

/-!
# Alternating projections followed by a pointwise perturbation
-/

noncomputable section
namespace DependentRotations
open Finset

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {P Q : ℕ → E →L[𝕜] E} {N k : ℕ} {v : E} {y : ℕ → E} {ρ : ℝ}

theorem Chain.fourth_adjacent (hp : Chain N P) (hq : Chain N Q) (hN : 0 < N)
    (k : ℕ) (v : E) :
    ∑ i ∈ range N, ‖((P (i+1) * Q (i+1))^k) v - ((P i * Q i)^k) v‖ ^ 2
      ≤ (2*Real.sqrt N) * (8^(4*k)*‖v‖^2) :=
  (hp.fourth_alternating hq (dyadic_const fourth_scale N v) k).adjacent hN

theorem Chain.fourth_sum (hp : Chain N P) (hq : Chain N Q) (hN : 0 < N)
    (hclose : ∀ i ≤ N, ‖y i - ((P i * Q i)^k) v‖ ≤ ρ^k * ‖v‖) :
    ∑ i ∈ range N, ‖y (i+1)-y i‖^2 ≤
      (4*Real.sqrt N*8^(4*k) + 8*N*ρ^(2*k))*‖v‖^2 := by
  refine (adjacent_comparison (x := fun i => ((P i * Q i)^k) v)
    hclose (hp.fourth_adjacent hq hN k v)).trans ?_
  rw [Nat.mul_comm 2 k, pow_mul ρ, mul_pow]
  exact le_of_eq (by ring)

theorem Chain.fourth_mean (hp : Chain N P) (hq : Chain N Q) (hN : 0 < N)
    (hclose : ∀ i ≤ N, ‖y i - ((P i * Q i)^k) v‖ ≤ ρ^k * ‖v‖) :
    (∑ i ∈ range N, ‖y (i+1)-y i‖^2) / N ≤
      (4*8^(4*k) / Real.sqrt N + 8*ρ^(2*k))*‖v‖^2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs := Real.sqrt_pos_of_pos hn
  have he : (4*8^(4*k)/Real.sqrt N) * N = 4*Real.sqrt N*8^(4*k) := by
    rw [div_mul_eq_mul_div, div_eq_iff hs.ne']
    calc
      _ = 4*8^(4*k)*(Real.sqrt N)^2 := by rw [Real.sq_sqrt hn.le]
      _ = _ := by ring
  rw [div_le_iff₀ hn]
  refine (hp.fourth_sum hq hN hclose).trans ?_
  rw [mul_right_comm (_ / _ + _) _ (N : ℝ), add_mul (_ / _) _ (N : ℝ), he]
  exact le_of_eq (by ring)

end DependentRotations
