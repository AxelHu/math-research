module
public import PriceTransfer.Coupling
public import Mathlib.Analysis.Complex.Hadamard

@[expose] public section

/-!
# Global interpolation of a finite frequency expansion

We place the original comparison at the centre of the strip
and write the multipliers as exp(z d) on -1 ≤ Re z ≤ 1.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open Complex.HadamardThreeLines

variable {X : Type*} [Fintype X]

/-- The finite exponential polynomial used for the comparison. -/
def deform (a : X → ℂ) (d : X → ℝ) (z : ℂ) :=
  ∑ x, Complex.exp (z * d x) * a x

theorem three_lines (a : X → ℂ) (d : X → ℝ) (L R : ℝ)
    (hl : ∀ z : ℂ, z.re = -1 → ‖deform a d z‖ ≤ L)
    (hr : ∑ x, Real.exp (d x) * ‖a x‖ ≤ R) :
    ‖∑ x, a x‖ ≤ √L * √R := by
  have hd : Differentiable ℂ (deform a d) := by
    unfold deform
    exact Differentiable.fun_sum fun i _ =>
      ((Complex.differentiable_exp.comp
        (differentiable_id.mul (differentiable_const (d i : ℂ)))).mul
          (differentiable_const (a i)))
  have hn (z : ℂ) :
      ‖deform a d z‖ ≤ ∑ x, Real.exp (z.re * d x) * ‖a x‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp [Complex.norm_exp]
  have hb : BddAbove ((norm ∘ deform a d) '' verticalClosedStrip (-1) 1) := by
    refine ⟨∑ x, Real.exp |d x| * ‖a x‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    refine (hn z).trans (sum_le_sum fun x _ => ?_)
    gcongr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hz))
  have hr' : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖deform a d z‖ ≤ R := by
    intro z hz
    change z.re = 1 at hz
    exact (hn z).trans (by simpa [hz] using hr)
  have hp := norm_le_interp_of_mem_verticalClosedStrip'
    (f := deform a d) (l := -1) (u := 1) (z := 0)
    (by norm_num) (by simp [verticalClosedStrip]) hd.diffContOnCl hb hl hr'
  rw [show (1 - ((0 : ℂ).re - -1) / (1 - -1) : ℝ) = 1/2 by norm_num,
      show (((0 : ℂ).re - -1) / (1 - -1) : ℝ) = 1/2 by norm_num] at hp
  simpa [deform, Real.sqrt_eq_rpow] using hp

variable {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A B G : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] [∀ i, AddCommGroup (G i)]
    {e : (∀ i, A i) ≃ (∀ i, B i)} {p : ∀ i, A i → G i} {q : ∀ i, B i → G i}

/-- The common-tail upper estimate combined with a uniform Hilbert
boundary estimate. Complex coefficients can carry arbitrary phases. -/
theorem Common.interpolate (c : Common e p q)
    (a : ∀ i, A i → ℝ) (b : ∀ i, B i → ℝ) (d : ∀ i, G i → ℝ) (C : ι → ℝ)
    (hc : ∀ i, 0 ≤ C i)
    (h : ∀ i v, Real.exp (d i v) * affinity (p i) (q i) (a i) (b i) v ≤ C i)
    (g : (∀ i, A i) → ℂ)
    (hg : ∀ x, ‖g x‖ = ∏ i, a i (x i) * b i (e x i))
    (L : ℝ)
    (hl : ∀ z : ℂ, z.re = -1 → ‖deform g (fun x => ∑ i, d i (c.left i x)) z‖ ≤ L) :
    ‖∑ x, g x‖ ≤ √L * √(∏ i, C i) := by
  apply three_lines _ _ _ _ hl
  convert c.bound a b d C hc h using 1
  apply sum_congr rfl
  intro x _
  rw [Real.exp_sum, hg, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (mul_assoc ..).symm

end
end PhasePrices.Transfer
