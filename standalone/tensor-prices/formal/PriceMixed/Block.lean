module
public import PriceMixed.Polar

@[expose] public section

/-!
# From a quadratic block test to a scalar rank estimate

Average over translations of both blocks along any chosen pair of
directions. At least one translate keeps the absolute mean. Factoring
the resulting integrand gives a scalar bicharacter test.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Matrix
open scoped BigOperators

theorem good_translate {X U : Type*} [AddCommGroup X] [Fintype X] [Fintype U]
    [Nonempty U] (F : X → ℂ) (p : U → X) :
    ∃ z : X, ‖𝔼 x, F x‖ ≤ ‖𝔼 u, F (z + p u)‖ := by
  have he : (𝔼 x, F x) = 𝔼 x, 𝔼 u, F (x + p u) := by
    rw [expect_comm]
    simp_rw [mean_shift F, Fintype.expect_const]
  obtain ⟨z, _, hz⟩ := exists_le_of_le_expect univ_nonempty
    (le_trans (congrArg norm he).le (norm_mean_le _))
  exact ⟨z, hz⟩

variable {K W I J L : Type*} [Field K] [AddCommGroup W] [Module K W]
  [Fintype I] [Fintype J] [Fintype L]

/-- Interaction of the two input blocks with arbitrary bounded factors
on each side. The two factors need not have product structure. -/
def block (P : Matrix L I K) (N : Matrix L J K) (χ : K → ℂ)
    (Q : L → W → K) (d : L → W) (f : (I → W) → ℂ) (g : (J → W) → ℂ)
    (z : (I → W) × (J → W)) : ℂ :=
  g z.2 * (f z.1 * χ (output P N Q d z))

variable [DecidableEq I] [DecidableEq J] [DecidableEq L] [Fintype W] [Fintype K]

/-- The scalar interaction rank for any pair of test-space directions. -/
theorem entries_charge {χ : K → ℂ} (hχ : Character χ)
    (P : Matrix L I K) (N : Matrix L J K)
    {Q : L → W → K} {H : L → W →ₗ[K] (W →ₗ[K] K)} (h : ∀ j, Polar (Q j) (H j))
    (d : L → W) {f : (I → W) → ℂ} {g : (J → W) → ℂ}
    (hf : Disk f) (hg : Disk g) {a : ℕ} {l : ℝ}
    (hm : Real.exp (-(2 ^ a * l)) ≤ ‖𝔼 z, block P N χ Q d f g z‖)
    (r t : W) :
    ((entries P N H r t).rank : ℝ) * Real.log (Fintype.card K) ≤ 2 * 2 ^ a * l := by
  let p := fun w : (I → K) × (J → K) => (line r w.1, line t w.2)
  obtain ⟨z, hz⟩ := good_translate (block P N χ Q d f g) p
  let F (u : I → K) := f (z.1 + line r u) * χ (output P N Q d (z + (line r u, 0)))
  let G (v : J → K) := g (z.2 + line t v) *
    χ (output P N Q d (z + (0, line t v)) - output P N Q d z)
  have hF : Disk F := by
    intro u
    unfold F
    rw [norm_mul, hχ.phase, mul_one]
    exact hf _
  have hG : Disk G := by
    intro v
    unfold G
    rw [norm_mul, hχ.phase, mul_one]
    exact hg _
  refine matrix_charge hχ _ hF hG (le_trans (hm.trans hz) ?_)
  refine le_of_eq (congrArg norm ?_)
  refine expect_congr rfl fun w _ => ?_
  simp only [p, block, output_translate P N h, hχ.add, F, G, Prod.fst_add, Prod.snd_add]
  ring

end
end PhasePrices.Mixed
