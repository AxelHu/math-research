module
public import PriceChain.Regular
public import PriceChain.Bounds

@[expose] public section

/-!
# Arbitrary auxiliary forms in characteristic two

The lower bounds use the dimensions of the *original* auxiliary
spaces. No nondegeneracy, symmetry, choice of simultaneous normal form
or compatibility with a preassigned endomorphism is assumed.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K X] [FiniteDimensional K Y] {n : ℕ}
    {C D : Form K X} {G H : Form K Y}

lemma congruent_dim {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {A B U V : Form K E}
    (h : Congruent (block A C) (block B D) (block U G) (block V H)) :
    finrank K X = finrank K Y := by
  have he := h.choose.finrank_eq
  rw [finrank_prod,finrank_prod] at he
  exact Nat.add_left_cancel he

variable [CharP K 2] [Finite K]

/-- For a fixed component the trajectory form has a nonalternating
witness of every length 1 through n−1. -/
theorem pencil_witness
    (h : Congruent (block (base K n 0) C) (block (base K n 1) D)
      (block (twist K n 0) C) (block (twist K n 1) D))
    {k : ℕ} (hk : k+2 ≤ n) : Witness (moments C D n) k :=
  every_length _ (moments_symm C D n)
    (extract_pencil (base_regular K n) (twist_regular K n) h) hk

theorem pencil_fixed
    (h : Congruent (block (base K n 0) C) (block (base K n 1) D)
      (block (twist K n 0) C) (block (twist K n 1) D)) :
    n * (n-1) / 2 ≤ finrank K X :=
  fixed_size (traceRecord C D n) (moments_symm C D n)
    (extract_pencil (base_regular K n) (twist_regular K n) h)

theorem pencil_different
    (h : Congruent (block (base K n 0) C) (block (base K n 1) D)
      (block (twist K n 0) G) (block (twist K n 1) H)) :
    n-1 ≤ finrank K X ∧ n-1 ≤ finrank K Y :=
  different_size (traceRecord C D n) (traceRecord G H n)
    (moments_symm C D n) (moments_stop C D n) (moments_stop G H n)
    (congruent_dim h) (extract_pencil (base_regular K n) (twist_regular K n) h)

end
end PhasePrices.Chain
