module
public import PriceTransfer.Projections
public import PriceTransfer.Strip

@[expose] public section

/-!
# The global comparison theorem

The expansion, the weighted Hilbert calculation and the analytic
interpolation refer to the same chain of Fourier multipliers. The
bijection is used only upon taking the final scalar average.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {X : Type*} [AddCommGroup X] [Fintype X]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A B G : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    [∀ i, AddCommGroup (G i)]
    {χ : ∀ i, A i → Dual X} {ψ : ∀ i, B i → Dual X}
    {e : (∀ i, A i) ≃ (∀ i, B i)}

def jointCoeff (a : ∀ i, A i → ℂ) (b : ∀ i, B i → ℂ) (i : ι)
    (v : A i × B i) : ℂ := a i v.1 * b i v.2

def coeff (e : (∀ i, A i) ≃ (∀ i, B i))
    (a : ∀ i, A i → ℂ) (b : ∀ i, B i → ℂ) (x : ∀ i, A i) : ℂ :=
  ∏ i, a i (x i) * b i (e x i)

omit [Fintype X] [Fintype ι] [LinearOrder ι] [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] in
lemma joint_factor (a : ∀ i, A i → ℂ) (b : ∀ i, B i → ℂ) (i : ι) (x : X) :
    factor (joint χ ψ) (jointCoeff a b) i x = factor χ a i x * factor ψ b i x := by
  simp only [factor, Fintype.sum_prod_type, jointCoeff, joint, AddChar.add_apply,
    Fintype.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] in
private def pairEquiv : ((∀ i, A i) × (∀ i, B i)) ≃ (∀ i, A i × B i) where
  toFun xy := pairLists xy.1 xy.2
  invFun u := (fun i => (u i).1, fun i => (u i).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma matched_mean (he : Matched χ ψ e)
    (a : ∀ i, A i → ℂ) (b : ∀ i, B i → ℂ) (m : ι → Dual X → ℂ) :
    (𝔼 x, stage (joint χ ψ) (jointCoeff a b) m univ x) =
      ∑ u, ∏ i, jointCoeff a b i (pairLists u (e u) i) *
        m i (freq (joint χ ψ) (univ.filter (· ≤ i)) (pairLists u (e u))) := by
  classical
  simp only [stage_full, expect_sum_comm, ← mul_expect, AddChar.expect_eq_ite]
  rw [← Equiv.sum_comp (pairEquiv (A := A) (B := B)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have hf (y : ∀ i, B i) :
      freq (joint χ ψ) univ (pairLists x y) = 0 ↔ e x = y := he x y
  have heq (y : ∀ i, B i) : pairEquiv (x, y) = pairLists x y := rfl
  simp [heq, hf, mul_ite]

namespace Projections

variable (P : Projections χ ψ G)

def profile (d : ∀ i, G i → ℝ) (i : ι) (φ : Dual X) := d i (P.left i φ)

lemma symbol_mean (he : Matched χ ψ e)
    (a : ∀ i, A i → ℂ) (b : ∀ i, B i → ℂ) (d : ∀ i, G i → ℝ) (z : ℂ) :
    (𝔼 x, stage (joint χ ψ) (jointCoeff a b) (symbol (P.profile d) z) univ x) =
      deform (coeff e a b) (fun u => ∑ i, d i ((P.common he).left i u)) z := by
  rw [matched_mean he, deform]
  apply sum_congr rfl
  intro u _
  rw [Complex.ofReal_sum, mul_sum, Complex.exp_sum, coeff, mul_comm, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [(P.common he).left_eq]
  simp only [symbol, profile, (P.prefix_label i u (e u)).1]
  rfl

lemma comparison_mean (he : Matched χ ψ e)
    (a : ∀ i, A i → ℂ) (b : ∀ i, B i → ℂ) :
    (𝔼 x, ∏ i, factor χ a i x * factor ψ b i x) = ∑ u, coeff e a b u := by
  have h (s : Finset ι) (x : X) :
      (∏ i ∈ s, factor χ a i x * factor ψ b i x) =
        stage (joint χ ψ) (jointCoeff a b) (fun _ _ => 1) s x := by
    induction s using Finset.induction_on_max with
    | empty => simp only [prod_empty, stage_empty]
    | insert i s hi ih =>
      rw [prod_insert (show i ∉ s from fun h => (lt_irrefl i) (hi i h)),
        stage_insert _ _ _ hi, multiplier_one, joint_factor, ih]
  simp only [h univ, matched_mean he, mul_one]
  rfl

/-- The transfer theorem for finite lists of Fourier expansions. The
two quantitative inputs are the coset-mask estimates per level and
the Hellinger estimates after projection. -/
theorem compare [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (he : Matched χ ψ e)
    (a : ∀ i, A i → ℂ) (b : ∀ i, B i → ℂ) (d : ∀ i, G i → ℝ) (C L : ι → ℝ)
    (hc : ∀ i, 0 ≤ C i) (hl : ∀ i, 0 ≤ L i)
    (h : ∀ i v, Real.exp (d i v) *
      affinity (P.p i) (P.q i) (fun t => ‖a i t‖) (fun t => ‖b i t‖) v ≤ C i)
    (hs : SliceBound (factor (joint χ ψ) (jointCoeff a b)) (P.profile d) L) :
    ‖𝔼 x, ∏ i, factor χ a i x * factor ψ b i x‖ ≤ √(∏ i, L i) * √(∏ i, C i) := by
  rw [comparison_mean he]
  apply (P.common he).interpolate _ _ d C hc h _ _ _
  · intro z hz
    rw [← symbol_mean]
    exact mean_stage_bound _ _ _ L hs hl z hz
  · intro u
    simp only [coeff, norm_prod, norm_mul]

end Projections

end
end PhasePrices.Transfer
