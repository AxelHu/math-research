module

public import PriceGrid.CutRanks
public import PriceGrid.Branches

/-!
# Signed outputs over arbitrary fields

The integer entries of the unnormalized local transform yield a matrix
over any field. The supported signs have the same exact flattening rank
even in characteristic two. The complex specialization is identified
with the original physical contraction.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (s : Z → Prop) (C : AddSubgroup ((j : J) → A j))
variable (w u : J → ℝ) [Fintype J] (P : ∀ j, Port (A j)) (σ : Z → Outcome C u)
variable [Fintype Z] [Fintype O] [∀ j, Fintype (A j)]

def signedWeight (K : Type) [Field K] (z : Z) (v : (j : J) → A j) : K :=
  if (σ z).2 (router C u P v).2 then -1 else 1

def signedOutput (K : Type) [Field K] (y : Boundary g A) : K :=
  ∑ c : O → C, if checks g C P (c,y) = (fun z => (σ z).1)
    then ∏ z, signedWeight C u P σ K z (readRow g C (c,y) z) else 0

theorem signedOutput_complex :
    signedOutput g C u P σ ℂ = rawBranch g C u P σ (fun _ => 1) := by
  funext y
  rw [rawBranch_eq]
  have hs (a : Bool) : (if a then (-1 : ℂ) else 1) = sign a := by cases a <;> rfl
  simp only [signedOutput, coefficient, signedWeight, hs, jointSign, one_mul]

variable (hw : Function.Injective w) {height : Z → ℝ}
variable (hg : Ordered g w height) (hs : High g s w) (K : Type) [Field K]

include hw hg in
theorem signedOutput_value (x : Solution g C P (fun z => (σ z).1)) :
    signedOutput g C u P σ K x.val.2 =
      ∏ z, signedWeight C u P σ K z (readRow g C x.val z) := by
  unfold signedOutput
  rw [Fintype.sum_eq_single x.val.1, ite_eq_left x.property]
  intro a ha
  apply ite_eq_right
  intro he
  exact ha ((unique_interior g C w P _ hw hg ⟨a,he⟩).unique he x.property)

include hw hg in
theorem signedOutput_supported :
    Supported g C P (fun z => (σ z).1) (signedOutput g C u P σ K) := by
  intro y
  constructor
  · intro he
    by_contra hn
    have hn' : ∀ c, checks g C P (c,y) ≠ (fun z => (σ z).1) := fun c hc => hn ⟨c,hc⟩
    exact he (by simp [signedOutput,hn'])
  · rintro ⟨c,hc⟩
    have he := signedOutput_value g C w u P σ hw hg K ⟨(c,y),hc⟩
    change signedOutput g C u P σ K y = _ at he
    rw [he]
    apply Finset.prod_ne_zero_iff.mpr
    intro z _
    unfold signedWeight
    split <;> simp

include hw hg hs in
theorem signedOutput_rank :
    Real.log (flattening g s (signedOutput g C u P σ K)).rank =
      ∑ o : O, cut C (fun j => s (g j o)) :=
  rank_product g s C w P _ hw hg hs _ (signedOutput_supported g C w u P σ hw hg K)
    (signedWeight C u P σ K) (signedOutput_value g C w u P σ hw hg K)

include hw hg hs in
theorem rawBranch_rank :
    Real.log (flattening g s (rawBranch g C u P σ (fun _ => 1))).rank =
      ∑ o : O, cut C (fun j => s (g j o)) := by
  rw [← signedOutput_complex]
  exact signedOutput_rank g s C w u P σ hw hg hs ℂ

end PhasePrices.Grid
