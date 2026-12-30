module
public import PriceTransfer.Certificate

@[expose] public section

/-!
# Explicit transfer estimate in physical coordinates

The input consists of two coordinate systems, the linear extensions
and quotient data, and deterministic slice parametrizations. Neither
endpoint estimate nor a loss bound on a previous partial product is
assumed.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {X W : Type*} [AddCommGroup X] [Fintype X]
    [AddCommGroup W] [Fintype W] [DecidableEq (Dual W)]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    {I : ι → Type} [∀ j, LinearOrder (I j)] [∀ j, Fintype (I j)]
    {R T G : ι → Type*}
    [∀ j, AddCommGroup (R j)] [∀ j, Fintype (R j)]
    [∀ j, AddCommGroup (T j)] [∀ j, Fintype (T j)]
    [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)] [∀ j, DecidableEq (G j)]

/-- The transfer estimate with an explicit charge per omitted slot
and per information coordinate. Each suffix shift may depend on the
whole sample. In particular neither coordinate system is required
to be triangular relative to the other. -/
theorem full_transfer
    (x : X ≃+ (∀ j, (I j → W) × R j)) (y : X ≃+ (∀ j, (I j → W) × T j))
    (P : Projections (pull x) (pull y) G) (C : ∀ j, Code (P.p j) (P.q j))
    (a b : ∀ j, I j → W → ℂ) (r : ∀ j, R j → ℂ) (s : ∀ j, T j → ℂ)
    (hr : ∀ j z, ‖r j z‖ ≤ 1) (hs : ∀ j z, ‖s j z‖ ≤ 1)
    (ε : ι → ℝ) (h0 : ∀ j, 0 ≤ ε j)
    (h1 : ∀ j, Real.exp 1 * (2 * ε j) ≤ 1)
    (ha : ∀ j i, Close (a j i) (ε j)) (hb : ∀ j i, Close (b j i) (ε j))
    (D : ∀ j, Slicing (C j) (P.left j) (a j) (b j)
      (fun t => punctured (a j) (r j) (x t j) * punctured (b j) (s j) (y t j)))
    (hx : ∀ i j, j < i → ∀ m z, x ((D i).u m z) j = 0)
    (hy : ∀ i j, j < i → ∀ m z, y ((D i).u m z) j = 0) :
    ‖𝔼 t, ∏ j, punctured (a j) (r j) (x t j) * punctured (b j) (s j) (y t j)‖ ≤
      Real.exp (∑ j,
        ((((D j).K : ℝ) + 2 * Real.exp 1 ^ 2 * (Fintype.card W : ℝ) * (C j).A.card) *
          ε j ^ 2 - costRate / 4 * ∑ i, deficit (a j i) (b j i))) := by
  let F (j : ι) (t : X) :=
    punctured (a j) (r j) (x t j) * punctured (b j) (s j) (y t j)
  have he (j) : 2 * (2 * ε j) ≤ 1 := by
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    exact (mul_le_mul_of_nonneg_right h2 (mul_nonneg (by norm_num) (h0 j))).trans (h1 j)
  let L j := Real.exp ((D j).lower (ε j))
  let U j := Real.exp ((C j).upper (ε j))
  let mask : SliceBound F (P.profile (fun j => (C j).d)) L :=
    { Index := fun j => I j → Bool
      Space := fun j => (D j).Space
      u := fun j => (D j).u
      p := fun _ => maskMass
      older := by
        intro i j hj m z t
        simp only [F, map_add, Pi.add_apply, hx i j hj, hy i j hj, add_zero]
      coverage := fun j => (D j).coverage
      bound := fun j => (D j).estimate (ha j) (hb j) (he j) }
  refine (physical x y P (fun j => punctured (a j) (r j)) (fun j => punctured (b j) (s j))
    (fun j => (C j).d) U L (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)
    (fun j => (C j).estimate _ _ _ _ (hr j) (hs j) (h0 j) (h1 j) (ha j) (hb j))
    mask).trans ?_
  unfold U L
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_half, ← Real.exp_half, ← Real.exp_add,
    Real.exp_le_exp, sum_div, sum_div, ← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  unfold Code.upper Slicing.lower
  ring

end
end PhasePrices.Transfer
