import ResonantClocks.Energy
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Iteration of the Hilbert-space net bound with an explicit error floor.
The extra finite recording coordinates can be included in the Hilbert
space: no dimension or cardinality enters the decay estimate.
-/

namespace ProductFibres
open ResonantClocks
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem iterate_energy (u : ℕ → ℝ) {b δ : ℝ} (hb : 0 ≤ b) (hδ : δ ≤ 1)
    (hu : 0 ≤ u 0) (h : ∀ n, δ * (u n - b) ≤ u n - u (n+1)) (n : ℕ) :
    u n ≤ b + Real.exp (-(n : ℝ) * δ) * u 0 := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - δ by linarith)
    have h2 := mul_le_mul_of_nonneg_right
      (show 1 - δ ≤ Real.exp (-δ) by linarith [Real.add_one_le_exp (-δ)])
      (mul_nonneg (Real.exp_pos (-(n : ℝ) * δ)).le hu)
    rw [Nat.cast_add, Nat.cast_one, show -((n : ℝ)+1)*δ = -δ + -(n : ℝ)*δ by ring,
      Real.exp_add]
    linarith [h n]

/-- A word of length L reaching a far translate up to error e yields
contraction to a squared norm floor of 2 e² in O(L²/c) steps. -/
theorem lifted_net_decay (p : I → ℝ) (A : I → E ≃ₗᵢ[ℝ] E) (x y : ℕ → E)
    (hp : ∑ i, p i = 1) (hm : ∀ k, ∑ i, p i • A i (x k) = x (k+1))
    {c L e : ℝ} (hc : 0 < c) (hmin : ∀ i, c ≤ p i)
    (hL : 0 < L) (hcL : c ≤ 8 * L ^ 2)
    (w : ℕ → List (I × I)) (hw : ∀ k, ((w k).length : ℝ) ≤ L)
    (hfar : ∀ k, ‖x k‖ ≤ ‖y k - x k‖)
    (hnet : ∀ k, ‖y k - moves A (w k) (x k)‖ ≤ e)
    (n : ℕ) :
    ‖x n‖^2 ≤ 2*e^2 + Real.exp (-(n : ℝ) * (c / (8 * L^2))) * ‖x 0‖^2 := by
  refine iterate_energy (fun k => ‖x k‖^2) (by positivity)
    ((div_le_one (by positivity : (0 : ℝ) < 8 * L^2)).mpr hcL) (sq_nonneg _) ?_ n
  intro k
  set D := ‖x k‖^2 - ‖x (k+1)‖^2
  have hd : 0 ≤ D := by
    rw [show D = _ from (bridge_variance p A (x k) (x (k+1)) hp (hm k)).symm]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc.le.trans (hmin i)) (sq_nonneg _)
  have hs : ‖x k‖ ≤ e + 2 * L * Real.sqrt (D / c) :=
    (energy_from_net p A (x k) (x (k+1)) (y k) hp (hm k) hc hmin (w k)
      (hfar k) (hnet k)).trans (by
        gcongr
        exact hw k)
  have hsq : ‖x k‖^2 ≤ 2*e^2 + 8*L^2*(D/c) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans ?_
    have h := Real.sq_sqrt (div_nonneg hd hc.le)
    nlinarith only [sq_nonneg (e - 2*L*Real.sqrt (D/c)),
      congrArg (fun a : ℝ => L^2*a) h]
  change c / (8*L^2) * (‖x k‖^2 - 2*e^2) ≤ D
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8*L^2)]
  have hss : (‖x k‖^2 - 2*e^2) * c ≤ (8*L^2*(D/c))*c :=
    mul_le_mul_of_nonneg_right (by linarith only [hsq]) hc.le
  rw [mul_assoc, div_mul_cancel₀ D hc.ne'] at hss
  linarith only [hss]

end ProductFibres
