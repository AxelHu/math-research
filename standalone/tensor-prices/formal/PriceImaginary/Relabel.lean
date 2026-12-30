module
public import PriceImaginary.Moment

/-!
# Relabelling rows of permutation moments

An auxiliary extension field can be used to find a test even when the
statement involves only permutations of Fin k.
-/

@[expose] public section

namespace PhasePrices.Imaginary

variable {J K H H' V : Type*}

/-- Transport each permutation simultaneously to the new row indices. -/
def rename (e : H ≃ H') (π : J → Equiv.Perm H) (j : J) : Equiv.Perm H' :=
  (e.symm.trans (π j)).trans e

def relabel (L : J → V → K) (e : H ≃ H') (π τ : J → Equiv.Perm H) :
    {x // Compatible L π τ x} ≃ {x // Compatible L (rename e π) (rename e τ) x} where
  toFun x := ⟨(x.val.1 ∘ e.symm, x.val.2 ∘ e.symm), by
    intro j i
    simpa [Function.comp_def, rename] using x.property j (e.symm i)⟩
  invFun y := ⟨(y.val.1 ∘ e, y.val.2 ∘ e), by
    intro j i
    simpa [Function.comp_def, rename] using y.property j (e i)⟩
  left_inv x := by apply Subtype.ext; simp [Function.comp_def]
  right_inv y := by apply Subtype.ext; simp [Function.comp_def]

theorem moment_rename [Fintype H] [Fintype H'] [Finite V]
    (L : J → V → K) (e : H ≃ H') (π τ : J → Equiv.Perm H)
    (hit : V → ℤ) (z : ℂ) :
    moment L (rename e π) (rename e τ) hit z = moment L π τ hit z := by
  classical
  let : Fintype {x // Compatible L π τ x} := Fintype.ofFinite _
  rw [moment_equiv _ _ _ _ _ (relabel L e π τ), moment_equiv _ _ _ _ _ (Equiv.refl _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  apply congrArg (z ^ ·)
  change (∑ i, hit (x.val.1 (e.symm i))) - (∑ i, hit (x.val.2 (e.symm i))) =
    (∑ i, hit (x.val.1 i)) - (∑ i, hit (x.val.2 i))
  exact congrArg₂ (· - ·) (e.symm.sum_comp (hit ∘ x.val.1)) (e.symm.sum_comp (hit ∘ x.val.2))

end PhasePrices.Imaginary
