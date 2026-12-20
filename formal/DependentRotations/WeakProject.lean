import DependentRotations.WeakPower

/-!
# Projecting an entire sequence costs a fixed constant

Keeping r and a separate allows any exponent strictly above two.
Orthogonality is used only through Chain and its adjacent pairing lemma.
-/

noncomputable section
namespace DependentRotations

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {P Q : ℕ → E →L[𝕜] E} {N : ℕ} {x : ℕ → E} {B r a : ℝ}

theorem Chain.dyadic_power (hp : Chain N P) (hx : DyadicLE N x r B)
    (ha : 0 < a) (hr : 1 ≤ r) (hg : (a+1)^2 ≤ a^2*r) :
    DyadicLE N (fun i => P i (x i)) r ((a+2)^2 * B) := by
  intro d t h0 ht hm
  have h := hp.project_energy (a := a+1) (by positivity) ht hm x
  have hj := hp.power_jumps hx ha hr hg d t h0 ht hm
  apply le_of_mul_le_mul_left _ (show 0 < a+1 by positivity)
  refine h.trans ?_
  calc
    _ ≤ (a+1+1)*((a+1)^2*(r^d*B)) + (a+1)*(a+1+1)*(r^d*B) :=
      add_le_add (mul_le_mul_of_nonneg_left hj (by positivity))
        (mul_le_mul_of_nonneg_left (hx d t h0 ht hm) (by positivity))
    _ = _ := by ring

theorem Chain.dyadic_alternating (hp : Chain N P) (hq : Chain N Q)
    (hx : DyadicLE N x r B) (ha : 0 < a) (hr : 1 ≤ r) (hg : (a+1)^2 ≤ a^2*r) (k : ℕ) :
    DyadicLE N (fun i => ((P i * Q i)^k) (x i)) r ((a+2)^(4*k) * B) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h := hp.dyadic_power (hq.dyadic_power ih ha hr hg) ha hr hg
    rw [show (a+2)^2*((a+2)^2*((a+2)^(4*k)*B)) = (a+2)^(4*(k+1))*B by
      rw [Nat.mul_succ,pow_add]; ring] at h
    simpa only [pow_succ' (P _ * Q _), ContinuousLinearMap.mul_apply] using h

theorem nested_dyadic_power (U : ℕ → Submodule 𝕜 E) [∀ i, (U i).HasOrthogonalProjection]
    (h : (∀ i j, i ≤ j → j ≤ N → U i ≤ U j) ∨
         (∀ i j, i ≤ j → j ≤ N → U j ≤ U i))
    (hx : DyadicLE N x r B) (ha : 0 < a) (hr : 1 ≤ r) (hg : (a+1)^2 ≤ a^2*r) :
    DyadicLE N (fun i => (U i).starProjection (x i)) r ((a+2)^2 * B) :=
  (chain_of_nested U h).dyadic_power hx ha hr hg

end DependentRotations
