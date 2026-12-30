module

public import OrderedGluing.Barrier

@[expose] public section

/-!
# Uniform inputs give optimality for every cyclic alphabet

Constant tests suffice for the lower bound. Only one direction is
needed to make the cyclic quotient uniform.
-/

noncomputable section
namespace OrderedPhases.Power.Residues

def flatLaw (X : Type) [Fintype X] [Nonempty X] : Law X where
  mass _ := 1 / Fintype.card X
  nonneg _ := by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (by exact_mod_cast Fintype.card_ne_zero)

variable {n : ℕ} [NeZero n] {X J D : Type} [AddCommGroup X] [Fintype X]
  (ℓ : X →+ ZMod n) (h : X) (hh : ℓ h = 1)

include hh

theorem flat_mean (z : Circle) :
    mean (flatLaw X) (phase ℓ z) = geometric n z / n := by
  let f := fun (x : X) (t : ZMod n) => (phase ℓ z (x + t.val • h) : ℂ)
  have he (t : ZMod n) : average (flatLaw X) (fun x => f x t) =
      mean (flatLaw X) (phase ℓ z) := by
    exact Fintype.sum_equiv (Equiv.addRight (t.val • h)) _ _ (fun _ => rfl)
  have hf (x : X) : average (uniform n) (f x) = geometric n z / n := by
    have h₀ : average (uniform n) (f x) = average (uniform n) (symbol z) := by
      refine Fintype.sum_equiv (Equiv.addLeft (ℓ x)) _ _ ?_
      intro t
      simp only [f, phase, uniform, map_add, map_nsmul, hh, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val, symbol, Equiv.coe_addLeft]
    rw [h₀, average]
    simp only [uniform, symbol, Circle.coe_pow, ← Finset.mul_sum,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [representatives (n := n) (fun i => (z : ℂ)^i)]
    unfold geometric
    ring
  have hv := average_swap (flatLaw X) (uniform n) f
  simp_rw [he, hf, average_const] at hv
  exact hv.symm

variable [Fintype J] (L : J → X → D)

theorem flat_lower (z : Circle) :
    ‖geometric n z‖ / n ≤ value L (flatLaw X) (phase ℓ z) := by
  let f := fun _ : J => fun _ : D => neutral
  have he : payoff L (flatLaw X) (phase ℓ z) f = mean (flatLaw X) (phase ℓ z) := by
    simp [payoff, f, neutral, mean]
  have hv := test_le L (flatLaw X) (phase ℓ z) f
  rwa [he, flat_mean ℓ h hh, norm_div, Complex.norm_natCast] at hv

theorem flat_sharp {c : ℝ} (hc : ∀ z : Circle, value L (flatLaw X) (phase ℓ z) ≤
    Real.exp (-c * chord (z^n)^2)) : c ≤ constant n := by
  apply geometric_barrier
  intro z
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [mul_comm]
  exact (div_le_iff₀ hn).mp ((flat_lower ℓ h hh L z).trans (hc z))

end OrderedPhases.Power.Residues
