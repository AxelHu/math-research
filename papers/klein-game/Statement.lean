import KleinGame

/-!
# Main formal statements for the Klein game

The negative clause is O₀. Perfect includes normalization, local
Hermitian involutions and the eight product eigenvector equations.
The lower bound allows an arbitrary reference index R.
-/

open KleinGame

example : (∃ M ψ, Perfect M ψ) ∧ ¬ Equatorial := separation

example : support.card = 32 := count

example : Perfect observable state := perfect

section LowerBound

open KleinGame.Lower

variable {X : Q → Type} {R : Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (A : (j : Q) → Q → Mat (X j)) (Ψ : R → Labels X → ℂ)
    (hA : ∀ j s, A j s * A j s = 1) (h : ∀ r, Wins A (Ψ r))

include hA h

example (i : Q) : 4 ∣ Module.finrank ℂ (localSpan Ψ i) := Lower.rank A Ψ hA h i

example (i : Q) (S : Submodule ℂ (X i → ℂ))
    (st : Stable A i S) (hs : S ≤ localSpan Ψ i) : 4 ∣ Module.finrank ℂ S :=
  stable_dimension A Ψ hA h i S st hs

example (i : Q) (hn : ∃ r, Ψ r ≠ 0) : 4 ≤ Fintype.card (X i) :=
  Lower.minimum A Ψ hA h i hn

end LowerBound
