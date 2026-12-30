module
public import SquareRepair.Minor

/-!
# Rank after blocking a bounded number of slots

A residual vanishing off a union of selected rows and columns gives
a rank bound without requiring a square matrix at the current level.
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

variable {K X Y H : Type*} [Field K] [Fintype X] [Fintype Y]

omit [Fintype X] in
lemma rank_add_le (A B : Matrix X Y K) : (A + B).rank ≤ A.rank + B.rank := by
  have hr := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  rw [← Matrix.mulVecLin_add, Matrix.finrank_range_mulVecLin] at hr
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at hs
  exact hr.trans ((Nat.le_add_right _ _).trans_eq hs)

/-- A matrix supported on a union of a few rows and columns. -/
lemma supported_rank (A : Matrix X Y K) (U : Finset X) (W : Finset Y)
    (h : ∀ x, x ∉ U → ∀ y, y ∉ W → A x y = 0) :
    A.rank ≤ U.card + W.card := by
  classical
  let B : Matrix X Y K := Matrix.of fun x y => if x ∈ U then A x y else 0
  have hB : B.rank ≤ U.card := by
    apply Matrix.rank_le_card_of_support_subset
    intro x hx
    by_contra hh
    exact hx (funext fun y => by simp [Matrix.row, B, show x ∉ U from hh])
  have hC : (A - B).rank ≤ W.card := by
    rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    intro y hy
    by_contra hh
    apply hy
    funext x
    by_cases hx : x ∈ U
    · simp [B, Matrix.row, hx]
    simp [B, Matrix.row, hx, h x hx y hh]
  have h0 := (rank_add_le B (A - B)).trans (Nat.add_le_add hB hC)
  rwa [add_sub_cancel] at h0

lemma residual_rank [Fintype H]
    (A : Matrix X Y K) (L : Matrix X H K) (M : Matrix H Y K)
    (U : Finset X) (W : Finset Y)
    (h : ∀ x, x ∉ U → ∀ y, y ∉ W → (L * M) x y = A x y) :
    A.rank ≤ Fintype.card H + (U.card + W.card) := by
  have hsub := supported_rank (A - L * M) U W
    (fun x hx y hy => by rw [Matrix.sub_apply, h x hx y hy, sub_self])
  have h0 := (rank_add_le (L * M) (A - L * M)).trans (Nat.add_le_add
    ((Matrix.rank_mul_le_left _ _).trans L.rank_le_card_width) hsub)
  rwa [add_sub_cancel] at h0

/-- Each previously selected slot blocks at most D tests in a new level. -/
lemma blocked_card {I T : Type*} [DecidableEq I]
    (ρ : X → I) (σ : T → I) (S : Finset T) (D : ℕ)
    (h : ∀ i, #{x | ρ x = i} ≤ D) :
    #{x | ρ x ∈ S.image σ} ≤ D * S.card := by
  refine (card_le_mul_card_image_of_maps_to (f := ρ) (t := S.image σ)
    (fun x hx => (mem_filter.mp hx).2) D ?_).trans (Nat.mul_le_mul_left _ card_image_le)
  intro i _
  exact (card_le_card fun x hx => mem_filter.mpr
    ⟨mem_univ x, (mem_filter.mp hx).2⟩).trans (h i)

variable {R C I J : Type*} [DecidableEq I] [DecidableEq J]

/-- A new level's row and column pools. Multiplicity is within this
level only. The same slot may have different tests at different levels. -/
structure Pool (R C : Type*) where
  rows : Finset R
  cols : Finset C

def Pool.mat (P : Pool R C) (A : Matrix R C K) : Matrix P.rows P.cols K :=
  Matrix.of fun x y => A x y

def Pool.thin (P : Pool R C) (ρ : R → I) (σ : C → J) (D : ℕ) : Prop :=
  (∀ i, #{x : P.rows | ρ x = i} ≤ D) ∧ (∀ j, #{y : P.cols | σ y = j} ≤ D)

lemma pool_rank (A : Matrix R C K) (ρ : R → I) (σ : C → J) (D : ℕ)
    (P : Pool R C) (ht : P.thin ρ σ D) (S : Finset (R × C))
    (b : C → R × C → K)
    (h : ∀ x ∈ P.rows, ρ x ∉ S.image (fun e => ρ e.1) →
      ∀ y ∈ P.cols, σ y ∉ S.image (fun e => σ e.2) →
        (∑ q ∈ S, A x q.2 * b y q) = A x y) :
    (P.mat A).rank ≤ (2 * D + 1) * S.card := by
  let L : Matrix P.rows S K := Matrix.of fun x e => A x e.val.2
  let M : Matrix S P.cols K := Matrix.of fun e y => b y e.val
  have hU := blocked_card (fun x : P.rows => ρ x) (fun e : R × C => ρ e.1) S D ht.1
  have hW := blocked_card (fun y : P.cols => σ y) (fun e : R × C => σ e.2) S D ht.2
  refine (residual_rank (P.mat A) L M _ _ ?_).trans
    ((Nat.add_le_add_left (Nat.add_le_add hU hW) _).trans_eq ?_)
  swap
  · rw [Fintype.card_coe]; ring
  intro x hx y hy
  have hxy := h x x.property (fun h' => hx (mem_filter.mpr ⟨mem_univ _, h'⟩))
    y y.property (fun h' => hy (mem_filter.mpr ⟨mem_univ _, h'⟩))
  rw [Matrix.mul_apply]
  rw [← sum_coe_sort] at hxy
  exact hxy

end
end PhasePrices.SquareRepair
