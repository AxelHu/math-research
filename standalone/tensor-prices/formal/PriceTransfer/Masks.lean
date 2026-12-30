module
public import PriceTransfer.Chain

@[expose] public section

/-!
# Iterating the weighted Hilbert endpoint

The input data are a family of coset averages, their characteristic
function coverage, and a one-level estimate on each physical fibre.
The previous stages are retained, with their full energy decay.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {X : Type*} [AddCommGroup X] [Fintype X]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- One finite family of random homomorphisms per level. The mask
domains may differ and may have nontrivial kernels. -/
structure SliceBound (F : ι → X → ℂ) (k : ι → Dual X → ℝ) (L : ι → ℝ) where
  Index : ι → Type
  [fin : ∀ i, Fintype (Index i)]
  Space : ∀ i, Index i → Type
  [group : ∀ i s, AddCommGroup (Space i s)]
  [finite : ∀ i s, Fintype (Space i s)]
  u : ∀ i s, Space i s →+ X
  p : ∀ i, Index i → ℝ
  older : ∀ i j, j < i → ∀ s y x, F j (x + u i s y) = F j x
  coverage : ∀ i ψ, Real.exp (-(k i ψ)) ^ 2 ≤ ∑ s, p i s * keep (u i s) ψ
  bound : ∀ i x, ∑ s, p i s * ‖slice (u i s) (F i) x‖ ^ 2 ≤ L i ^ 2

attribute [instance] SliceBound.fin SliceBound.group SliceBound.finite

variable (χ : ∀ i, A i → Dual X) (a : ∀ i, A i → ℂ)

lemma stage_invariant (m : ι → Dual X → ℂ) (s : Finset ι) {v : X}
    (h : ∀ j ∈ s, ∀ x, factor χ a j (x + v) = factor χ a j x) :
    ∀ x, stage χ a m s (x + v) = stage χ a m s x := by
  induction s using Finset.induction_on_max with
  | empty => simp [stage_empty]
  | insert i s hi ih =>
    rw [stage_insert χ a m hi]
    apply multiplier_invariant
    intro x
    rw [h i (mem_insert_self ..), ih (fun j hj => h j (mem_insert_of_mem hj))]

/-- The multiplier profile for a strip centred at zero. -/
def symbol (k : ι → Dual X → ℝ) (z : ℂ) (i : ι) (ψ : Dual X) : ℂ :=
  Complex.exp (z * k i ψ)

theorem stage_energy (k : ι → Dual X → ℝ) (L : ι → ℝ)
    (h : SliceBound (factor χ a) k L) (z : ℂ) (hz : z.re = -1) (s : Finset ι) :
    (𝔼 x, ‖stage χ a (symbol k z) s x‖ ^ 2) ≤ (∏ i ∈ s, L i) ^ 2 := by
  induction s using Finset.induction_on_max with
  | empty => simp [stage_empty]
  | insert i s hi ih =>
    have hn : i ∉ s := fun h => (lt_irrefl i) (hi i h)
    rw [stage_insert χ a _ hi, prod_insert hn, mul_pow]
    refine (layer_energy (h.u i) (h.p i) _ _ _ _ ?_ ?_ (h.bound i)).trans
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
    · intro ψ
      simpa [symbol, Complex.norm_exp, hz] using h.coverage i ψ
    · intro t y
      exact stage_invariant χ a _ _ (fun j hj => h.older i j (hi j hj) t y)

theorem mean_stage_bound (k : ι → Dual X → ℝ) (L : ι → ℝ)
    (h : SliceBound (factor χ a) k L) (hL : ∀ i, 0 ≤ L i) (z : ℂ) (hz : z.re = -1) :
    ‖𝔼 x, stage χ a (symbol k z) univ x‖ ≤ ∏ i, L i := by
  have hp := (mean_square (stage χ a (symbol k z) univ)).trans
    (stage_energy χ a k L h z hz univ)
  exact le_of_sq_le_sq hp (prod_nonneg fun i _ => hL i)

end
end PhasePrices.Transfer
