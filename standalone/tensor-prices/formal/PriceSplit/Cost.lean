module
public import PriceSplit.Minor

/-!
# The number of possible values of a low-rank change

A scalar matrix of rank r acting on a finite vector alphabet V takes
exactly |V|^r values. Consequently, sorting the inputs by the effect of
a rank-r correction requires at most this many classes.
-/

@[expose] public section

namespace PhasePrices.Split

open Module Submodule Finset

variable {K α β V : Type*} [Field K] [Fintype β]

/-- A rank deficit cannot exceed the rank of the change. -/
theorem rank_difference [Fintype α] (A B : Matrix α β K) :
    A.rank ≤ B.rank + (A - B).rank := by
  have h : span K (Set.range A.row) ≤
      span K (Set.range B.row) ⊔ span K (Set.range (A - B).row) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_sup.mpr ⟨B i, subset_span ⟨i, rfl⟩, A i - B i,
      subset_span ⟨i, rfl⟩, add_sub_cancel _ _⟩
  have he := (Submodule.finrank_mono h).trans (finrank_add_le_finrank_add_finrank _ _)
  simpa only [Matrix.finrank_span_range_row] using he

variable [AddCommGroup V] [Module K V]

/-- Scalar row operations on letters with values in any module. -/
def applyRows (A : Matrix α β K) (x : β → V) (i : α) : V :=
  ∑ j, A i j • x j

/-- Independent scalar rows remain surjective on vector letters. -/
theorem applyRows_surjective [Fintype α] (A : Matrix α β K)
    (ha : LinearIndependent K A.row) :
    Function.Surjective (applyRows A (V := V)) := by
  classical
  intro y
  have hs := ha.mulVec_surjective
  choose X hX using hs
  let z (i : α) := X (Pi.single i 1)
  refine ⟨fun j => ∑ i, z i j • y i, funext fun l => ?_⟩
  have hp (i : α) : ∑ j, A l j * z i j = if l = i then 1 else 0 := by
    have he := congrFun (hX (Pi.single i 1)) l
    rw [Pi.single_apply] at he
    exact he
  simp only [applyRows, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hp]
  simp

/-- The image size of a matrix acting on vector-valued entries.
No assumption that the base field itself is finite is needed. -/
theorem card_applyRows [Fintype α] [Finite V] (A : Matrix α β K) :
    Nat.card (Set.range (applyRows A (V := V))) = Nat.card V ^ A.rank := by
  classical
  obtain ⟨κ, e, he, hspan, hlin⟩ := exists_linearIndependent' K A.row
  let : Finite κ := Finite.of_injective e he
  let : Fintype κ := Fintype.ofFinite κ
  let f (y : Set.range (applyRows A (V := V))) : κ → V := y.val ∘ e
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
      apply Subtype.ext
      ext i
      have hrow : A i ∈ span K (Set.range (A.row ∘ e)) :=
        hspan.symm ▸ subset_span ⟨i, rfl⟩
      change ∑ j, A i j • x j = ∑ j, A i j • y j
      generalize A i = v at hrow ⊢
      induction hrow using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨u, rfl⟩ := hv
        exact congrFun h u
      | zero => simp
      | add a b _ _ ha hb => simp only [Pi.add_apply, add_smul, sum_add_distrib, ha, hb]
      | smul a b _ hb => simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hb]
    · intro y
      obtain ⟨x, hx⟩ := applyRows_surjective (A.submatrix e id) hlin y
      exact ⟨⟨applyRows A x, x, rfl⟩, hx⟩
  have hd := finrank_span_eq_card hlin
  rw [hspan, Matrix.finrank_span_range_row] at hd
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fun, Nat.card_eq_fintype_card (α := κ), hd]

end PhasePrices.Split
