module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A pivot criterion for a nonsingular minor

Rows and columns of a square minor need not have the same index type.
We therefore express nonsingularity by full rank and equal cardinalities.
The interpolation criterion gives a Schur complement argument without
any ordering of the two sets of indices.
-/

@[expose] public section

namespace PhasePrices.Split

open Module Submodule Finset

variable {K α β : Type*} [Field K]

/-- Span of the specified rows, before restricting the columns. -/
noncomputable def rows (A : Matrix α β K) (R : Finset α) : Submodule K (β → K) :=
  span K (Set.range fun j : R => A j)

theorem row_mem (A : Matrix α β K) {R : Finset α} {j : α} (hj : j ∈ R) :
    A j ∈ rows A R :=
  subset_span ⟨⟨j, hj⟩, rfl⟩

theorem rows_mono (A : Matrix α β K) {R S : Finset α} (h : R ⊆ S) :
    rows A R ≤ rows A S := by
  apply span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact row_mem A (h j.property)

theorem rows_dim_le (A : Matrix α β K) (R : Finset α) :
    finrank K (rows A R) ≤ #R := by
  exact (finrank_range_le_card (R := K) fun j : R => A j).trans_eq (Fintype.card_coe R)

/-- A square minor of full rank. -/
def Minor (A : Matrix α β K) (R : Finset α) (I : Finset β) : Prop :=
  #R = #I ∧ (A.submatrix (fun j : R => j.val) (fun k : I => k.val)).rank = #I

theorem minor_empty (A : Matrix α β K) : Minor A ∅ ∅ := by
  have h := (A.submatrix (fun j : (∅ : Finset α) => j.val)
    (fun k : (∅ : Finset β) => k.val)).rank_le_card_width
  exact ⟨rfl, Nat.eq_zero_of_le_zero (by simpa using h)⟩

theorem minor_iff (A : Matrix α β K) (R : Finset α) (I : Finset β) :
    Minor A R I ↔ #R = #I ∧
      ∀ t : β → K, ∃ x ∈ rows A R, ∀ k ∈ I, x k = t k := by
  let f := LinearMap.funLeft K K (fun i : I => i.val)
  have he : finrank K ((rows A R).map f) =
      (A.submatrix (fun j : R => j.val) (fun k : I => k.val)).rank := by
    unfold rows
    rw [map_span, ← Set.range_comp, ← Matrix.finrank_span_range_row]
    rfl
  unfold Minor
  rw [← he]
  refine and_congr_right fun _ => ⟨fun h t => ?_, fun h => ?_⟩
  · have ht : (rows A R).map f = ⊤ :=
      eq_top_of_finrank_eq (by simpa using h)
    have hm : f t ∈ (rows A R).map f := ht ▸ mem_top
    obtain ⟨x, hx, hxt⟩ := hm
    exact ⟨x, hx, fun k hk => congrFun hxt ⟨k, hk⟩⟩
  · classical
    have ht : (rows A R).map f = ⊤ := by
      apply eq_top_iff.mpr
      intro t _
      obtain ⟨x, hx, hxt⟩ := h (fun k => if hk : k ∈ I then t ⟨k, hk⟩ else 0)
      refine ⟨x, hx, ?_⟩
      ext i
      exact (hxt i i.property).trans (dite_eq_left i.property)
    rw [ht, finrank_top, Module.finrank_pi, Fintype.card_coe]

variable {A : Matrix α β K} {R : Finset α} {I : Finset β}

theorem Minor.cancel (h : Minor A R I) (j : α) :
    ∃ x ∈ rows A R, ∀ k ∈ I, A j k = x k := by
  obtain ⟨x, hx, hxt⟩ := ((minor_iff A R I).mp h).2 (A j)
  exact ⟨x, hx, fun k hk => (hxt k hk).symm⟩

/-- A nonzero residual anywhere outside the pivot columns extends the minor. -/
theorem Minor.grow [DecidableEq α] [DecidableEq β] (h : Minor A R I)
    {j : α} (hj : j ∉ R) {x : β → K} (hx : x ∈ rows A R)
    (hI : ∀ k ∈ I, A j k = x k) {k : β} (hk : A j k ≠ x k) :
    Minor A (insert j R) (insert k I) := by
  have hkI : k ∉ I := fun hk' => hk (hI k hk')
  refine (minor_iff ..).mpr ⟨by simp [hj, hkI, h.1], ?_⟩
  intro t
  obtain ⟨z, hz, hzt⟩ := ((minor_iff A R I).mp h).2 t
  let c := (t k - z k) / (A j k - x k)
  have hm := rows_mono A (subset_insert j R)
  refine ⟨z + c • (A j - x), add_mem (hm hz)
    (smul_mem _ c (sub_mem (row_mem A (mem_insert_self j R)) (hm hx))), ?_⟩
  intro l hl
  rcases mem_insert.mp hl with rfl | hl
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, c,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hk)]
    exact add_sub_cancel _ _
  · simp [hI l hl, hzt l hl]

/-- Vectors supported on a prescribed set of columns. -/
def onColumns (K : Type*) [Field K] (C : Finset β) : Submodule K (β → K) where
  carrier := {x | ∀ k ∉ C, x k = 0}
  add_mem' := by
    intro a b ha hb k hk
    simp [ha k hk, hb k hk]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c a ha k hk
    simp [ha k hk]

theorem onColumns_dim_le (K : Type*) [Field K] (C : Finset β) :
    finrank K (onColumns K C) ≤ #C := by
  let f := (LinearMap.funLeft K K (fun i : C => i.val)).comp (onColumns K C).subtype
  have hi : Function.Injective f := by
    intro x y h
    ext k
    by_cases hk : k ∈ C
    · exact congrFun h ⟨k, hk⟩
    · rw [x.property k hk, y.property k hk]
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end PhasePrices.Split
