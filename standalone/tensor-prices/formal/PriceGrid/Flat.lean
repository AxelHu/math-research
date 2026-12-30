module

public import PriceGrid.Spectrum
public import PriceGrid.Outputs

/-!
# Flatness of the measured branches

At every compatible threshold, the squared nonzero singular value of
the unnormalized signed branch equals its total squared mass divided by
its rank. We state the invariant in the form of a cubic matrix identity.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical Matrix

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (s : Z → Prop) (C : AddSubgroup ((j : J) → A j))
variable (w u : J → ℝ) [Fintype J] (P : ∀ j, Port (A j)) (h : Z → AddChar C ℂ)
variable (σ : Z → Outcome C u) [Fintype Z] [Fintype O] [∀ j, Fintype (A j)]
variable (hw : Function.Injective w) {height : Z → ℝ}
variable (hg : Ordered g w height) (hs : High g s w)

include hw hg hs in
theorem opposite_reads :
    Rectangular.Reads (view g s C P h) (view g (fun z => ¬s z) C P h)
      (seen g (fun z => ¬s z) C w P h) (seen g (fun z => ¬s z) C (-w) P h) where
  full := by
    intro v
    obtain ⟨x,hx⟩ := (seen_pair g s C (-w) P h (injective_neg _ hw)
      (reverse_ordered _ _ hg)).surjective (0,v)
    exact ⟨x,congrArg Prod.snd hx⟩
  same := seen_iff g _ C (-w) P h (injective_neg _ hw)
    (reverse_ordered _ _ hg) (reverse_high _ _ _ hs)
  free := by
    intro x t
    have hb := seen_pair g s C w P h hw hg
    obtain ⟨y,hy⟩ := hb.surjective (seen g s C w P h x,t)
    have he := seen_iff g s C w P h hw hg hs
    refine ⟨y, ⟨(he _ _).mp (congrArg Prod.fst hy), congrArg Prod.snd hy⟩, ?_⟩
    rintro z ⟨hr,ht⟩
    exact hb.injective ((Prod.ext ((he z x).mpr hr) ht).trans hy.symm)

def blockArea : ℕ := Nat.card (Slice g s (Digit C (-w))) *
  Nat.card (Slice g (fun z => ¬s z) (Digit C w))

include hw hg hs in
theorem classes_area :
    Nat.card (Classes g s C P h) * blockArea g s C w =
      alphabetIndex C ^ (Fintype.card Z - Fintype.card O) := by
  rw [blockArea, ← mul_assoc, classes_card g s C w P h hw hg hs, ← Nat.card_prod,
    ← Nat.card_congr (halves g s (Digit C w)), Nat.card_eq_fintype_card,
    card_boundary, card_digit_alphabet C w P hw]

def branchMatrix := flattening g s (rawBranch g C u P σ (fun _ => 1))

include hw hg hs in
theorem branchMatrix_rank :
    (branchMatrix g s C u P σ).rank = Nat.card (Classes g s C P (fun z => (σ z).1)) := by
  rw [branchMatrix, ← signedOutput_complex]
  exact rank_product_card g s C w P _ hw hg hs _ (signedOutput_supported _ _ _ _ P σ hw hg ℂ)
    (signedWeight C u P σ ℂ) (signedOutput_value _ _ _ _ P σ hw hg ℂ)

include hw hg hs in
theorem branchMatrix_cubic :
    branchMatrix g s C u P σ * (branchMatrix g s C u P σ)ᴴ * branchMatrix g s C u P σ =
      (blockArea g s C w : ℂ) • branchMatrix g s C u P σ := by
  let k := fun z => (σ z).1
  let v := signedWeight C u P σ ℂ
  obtain ⟨a,ha⟩ := product_on_side g s C w P k hw hg hs v
  obtain ⟨b,hb⟩ := product_on_side g (fun z => ¬s z) C (-w) P k (injective_neg _ hw)
    (reverse_ordered _ _ hg) (reverse_high _ _ _ hs) v
  rw [branchMatrix, ← signedOutput_complex, blockArea, Nat.cast_mul]
  refine (solution_rectangles g s C w P k hw hg hs).cubic _
    (support_matrix _ _ _ _ k _ (signedOutput_supported g C w u P σ hw hg ℂ))
    b a ?_ ?_ (solution_reads g s C w P k hw hg hs) (opposite_reads g s C w P k hw hg hs)
  · intro x
    rw [entry, signedOutput_value g C w u P σ hw hg ℂ x, hb, ha, mul_comm]
    convert (Fintype.prod_subtype_mul_prod_subtype s
      (fun z => v z (readRow g C x.val z))).symm using 3
    congr 2
    apply Subsingleton.elim
  · intro x
    rw [entry, signedOutput_value g C w u P σ hw hg ℂ x, norm_prod]
    refine Finset.prod_eq_one fun z _ => ?_
    unfold signedWeight
    split <;> simp

include hw hg hs in
theorem branchMatrix_area :
    (branchMatrix g s C u P σ).rank * blockArea g s C w =
      alphabetIndex C ^ (Fintype.card Z - Fintype.card O) := by
  rw [branchMatrix_rank g s C w u P σ hw hg hs, classes_area g s C w P _ hw hg hs]

end PhasePrices.Grid
