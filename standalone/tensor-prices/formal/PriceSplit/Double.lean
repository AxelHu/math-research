module
public import PriceSplit.Complete

/-!
# Two disjoint column bases

A full-rank minor is equivalent to an invertible square matrix after
choosing an identification of its row and column types. Restricting to
a row set preserves the available minors, with their ambient indices.
-/

@[expose] public section

namespace PhasePrices.Split

open Module Submodule Finset

variable {K α β : Type*} [Field K]

/-- Two nonsingular minors with the same rows and disjoint columns. -/
def Double (A : Matrix α β K) (R : Finset α) (I I' : Finset β) : Prop :=
  Disjoint I I' ∧ Minor A R I ∧ Minor A R I'

theorem exists_max_double [Fintype α] (A : Matrix α β K) :
    ∃ R I I', Double A R I I' ∧ ∀ R' S S', Double A R' S S' → #R' ≤ #R := by
  classical
  let X : Finset (Finset α) := univ.filter (fun R => ∃ I I', Double A R I I')
  have he : X.Nonempty := ⟨∅, mem_filter.mpr
    ⟨mem_univ _, ∅, ∅, disjoint_empty_left _, minor_empty A, minor_empty A⟩⟩
  obtain ⟨R, hR, hmax⟩ := X.exists_max_image card he
  obtain ⟨I, I', h⟩ := (mem_filter.mp hR).2
  exact ⟨R, I, I', h, fun R' S S' hd =>
    hmax R' (mem_filter.mpr ⟨mem_univ _, S, S', hd⟩)⟩

/-- The uniform column increments used with this minor give uniform
row increments over a finite field. The map is bijective over any field. -/
theorem Minor.mulVec_bijective {A : Matrix α β K} {R : Finset α} {I : Finset β}
    (h : Minor A R I) :
    Function.Bijective (A.submatrix (fun j : R => j.val) (fun k : I => k.val)).mulVec := by
  let B := A.submatrix (fun j : R => j.val) (fun k : I => k.val)
  have hr : B.rank = Fintype.card R := h.2.trans (h.1.symm.trans (Fintype.card_coe R).symm)
  have hs : Function.Surjective B.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr
  have hd : finrank K (I → K) = finrank K (R → K) := by simp [h.1]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.mulVecLin) hd).mpr hs
  exact ⟨hi, hs⟩

/-- Switch freely between the full-rank and invertible formulations. -/
theorem minor_iff_unit [DecidableEq α] (A : Matrix α β K) (R : Finset α) (I : Finset β) :
    Minor A R I ↔ ∃ e : R ≃ I,
      IsUnit (A.submatrix (fun j : R => j.val) (fun j : R => (e j).val)) := by
  let B := A.submatrix (fun j : R => j.val) (fun k : I => k.val)
  have he (e : R ≃ I) : IsUnit (A.submatrix (fun j : R => j.val)
      (fun j : R => (e j).val)) ↔ B.rank = #I := by
    rw [← Matrix.vecMul_surjective_iff_isUnit, Matrix.vecMul_surjective_iff_rank_eq_card]
    change (B.submatrix (Equiv.refl R) e).rank = Fintype.card R ↔ B.rank = #I
    rw [Matrix.rank_submatrix, Fintype.card_congr e, Fintype.card_coe]
  constructor
  · intro h
    let e : R ≃ I := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using h.1)
    exact ⟨e, (he e).mpr h.2⟩
  · rintro ⟨e, hu⟩
    exact ⟨by simpa only [Fintype.card_coe] using Fintype.card_congr e, (he e).mp hu⟩

/-- The pivot rows of a restricted matrix give the same pivot rows
in the original ambient index set. -/
theorem Minor.ambient [DecidableEq α] {A : Matrix α β K} {J : Finset α}
    {R : Finset J} {I : Finset β} (h : Minor (onRows A J) R I) :
    Minor A (R.image Subtype.val) I := by
  have hs : rows (onRows A J) R ≤ rows A (R.image Subtype.val) := by
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact row_mem A (mem_image_of_mem _ j.property)
  refine (minor_iff ..).mpr ⟨(card_image_of_injective _ Subtype.val_injective).trans h.1, ?_⟩
  intro t
  obtain ⟨x, hx, he⟩ := ((minor_iff ..).mp h).2 t
  exact ⟨x, hs hx, he⟩

theorem Double.ambient [DecidableEq α] {A : Matrix α β K} {J : Finset α}
    {R : Finset J} {I I' : Finset β} (h : Double (onRows A J) R I I') :
    Double A (R.image Subtype.val) I I' :=
  ⟨h.1, h.2.1.ambient, h.2.2.ambient⟩

theorem exists_max_double_on (A : Matrix α β K) (J : Finset α) :
    ∃ R ⊆ J, ∃ I I', Double A R I I' ∧
      ∀ R' ⊆ J, ∀ S S', Double A R' S S' → #R' ≤ #R := by
  classical
  let X := J.powerset.filter (fun R => ∃ I I', Double A R I I')
  have he : X.Nonempty := ⟨∅, mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), ∅, ∅, disjoint_empty_left _, minor_empty A, minor_empty A⟩⟩
  obtain ⟨R, hR, hmax⟩ := X.exists_max_image card he
  obtain ⟨hsub, I, I', h⟩ := mem_filter.mp hR
  exact ⟨R, mem_powerset.mp hsub, I, I', h, fun R' hR' S S' hd =>
    hmax R' (mem_filter.mpr ⟨mem_powerset.mpr hR', S, S', hd⟩)⟩

end PhasePrices.Split
