module

public import PriceGrid.Dimensions
public import PriceGrid.Flat

/-!
# The flat cut identity in the original parameters

The nonzero singular values of each signed output are equal. The cubic
identity below is denominator free. The mass is the size of the support
and the rank is the product of the original ranks.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical Matrix

/-- Multiplying by the rank keeps the identity division free. -/
def Flat {R B : Type} [Finite R] [Finite B] (M : Matrix R B ℂ) (mass : ℕ) : Prop :=
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite B
  (M.rank : ℂ) • (M * Mᴴ * M) = (mass : ℂ) • M

section General

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (s : Z → Prop) (C : AddSubgroup ((j : J) → A j))
variable (w u : J → ℝ) [Fintype J] (P : ∀ j, Port (A j)) (σ : Z → Outcome C u)
variable [Fintype Z] [Fintype O] [∀ j, Fintype (A j)]

theorem branch_flat (hw : Function.Injective w) {height : Z → ℝ}
    (hg : Ordered g w height) (hs : High g s w) :
    Flat (flattening g s (signedOutput g C u P σ ℂ))
      (alphabetIndex C ^ (Nat.card Z - Nat.card O)) := by
  rw [signedOutput_complex]
  change Flat (branchMatrix g s C u P σ) _
  let r : Fintype (Slice g (fun z => ¬s z) A) := inferInstance
  let b : Fintype (Slice g s A) := inferInstance
  unfold Flat
  rw [Subsingleton.elim (Fintype.ofFinite (Slice g (fun z => ¬s z) A)) r,
    Subsingleton.elim (Fintype.ofFinite (Slice g s A)) b]
  rw [branchMatrix_cubic g s C w u P σ hw hg hs, smul_smul,
    ← Nat.cast_mul,branchMatrix_area g s C w u P σ hw hg hs]
  simp only [Nat.card_eq_fintype_card]

end General

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))
variable (n : ℕ) (w : I → ℝ) (t : ℝ)

theorem grid_flat (σ : Labels F C n) :
    Flat (flattening (lattice _ n) (above F n w t) (output F C n σ ℂ))
      (alphabetIndex C ^ excess (Fine F) n) := by
  have he := branch_flat _ _ (splitCode F C) (order (lifted F w)) (reference F)
    (ports F) σ (order_injective _) (lattice_ordered n _) (above_high F n w t)
  rw [split_index] at he
  simp only [Box,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := Fine F)] at he
  exact he

end PhasePrices.Grid
