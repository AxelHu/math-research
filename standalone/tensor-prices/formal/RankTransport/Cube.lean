module
public import RankTransport.Readout
public import RankTransport.Comparison

/-!
# Realization with all linear observations and actual minimal errors
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K] [Fintype K]

def profileCount (b s : I → ℝ) (p t : ℝ) := #{i | b i ≤ p ∧ t ≤ s i}

def evaluations (K : Type*) (I : Type*) : Matrix (I → K) I K := Matrix.of (fun r i => r i)

lemma full_rank_cube (P : (I → Bool) → ℝ) (hn : ∀ x, 0 ≤ P x) (hd : descending P)
    (b s : I → ℝ) (hm : ∀ i, meanBit P id i = b i) (p t : ℝ) :
    rankAt (evaluations K I) (bestLoss P) s p t = profileCount b s p t := by
  let U := univ.filter (fun i => b i ≤ p ∧ t ≤ s i)
  let V := univ.filter (fun r : I → K => bestLoss P r ≤ p)
  let T := heavy s t
  let A := rectangle (evaluations K I) V T
  let col : U → T := fun i => ⟨i.val,mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp i.property).2.2⟩⟩
  let row : U → V := fun i => ⟨Pi.single i.val (1 : K),mem_filter.mpr ⟨mem_univ _,
    (bestLoss_le _ _ 0).trans ((axis_loss P i.val).trans_le ((hm i.val).trans_le
      (mem_filter.mp i.property).2.1))⟩⟩
  change A.rank = U.card
  apply le_antisymm
  · let S := univ.image col
    have he : Function.support A.transpose.row ⊆ (S : Set T) := by
      intro j hj
      change A.transpose.row j ≠ 0 at hj
      by_contra hnS
      apply hj
      funext r
      change r.val j.val = 0
      by_contra hr
      have hb : b j.val ≤ p := (hm _).symm.trans_le
        ((row_lower P hn hd r.val (modal P r.val) j.val hr).trans (mem_filter.mp r.property).2)
      have hu : j.val ∈ U := mem_filter.mpr ⟨mem_univ _,hb,(mem_filter.mp j.property).2⟩
      exact hnS (mem_image.mpr ⟨⟨j.val,hu⟩,mem_univ _,rfl⟩)
    rw [← Matrix.rank_transpose]
    refine (A.transpose.rank_le_card_of_support_subset S he).trans
      (card_image_le.trans ?_)
    simp
  have he : A.submatrix row col = 1 := by
    ext i j
    change (Pi.single i.val (1 : K) : I → K) j.val = _
    simp only [Matrix.one_apply,Pi.single_apply,Subtype.val_inj,eq_comm]
  have h := A.rank_submatrix_le row col
  rwa [he,Matrix.rank_one,Fintype.card_coe] at h

/-- The independent law reads each coordinate exactly once. The comparison
uses a best target for every coefficient vector over K. -/
def cube (K : Type*) [Field K] [Fintype K]
    (P : (I → Bool) → ℝ) (s : I → ℝ) (hn : ∀ x, 0 ≤ P x)
    (h1 : ∑ x, P x = 1) (hs : ∀ i, 0 ≤ s i) (hh : ∀ i, s i ≤ 1 / 2) :
    Comparison K (I → Bool) (I → K) I (fun _ : I => Bool) where
  μ := P
  ν := binary s
  P := fun i => letter (s i)
  obs := readWord
  target := modal P
  f := fun i y r => if y then r i else 0
  h := 0
  slot := id
  u := fun _ => false
  v := fun _ => true
  b := bestLoss P
  s := s
  μ_nn := hn
  μ_total := h1
  ν_nn := binary_nn _ hs (fun i => by linarith [hh i])
  p_nn := fun i y => letter_nonneg _ (hs i) (by linarith [hh i]) y
  p_total := fun i => by simp [letter]
  push := by
    intro F
    refine sum_congr rfl fun x _ => ?_
    change binary s x * F (readWord x) =
      binary s x * F (0 + ∑ i, fun r : I → K => if x i then r i else 0)
    rw [zero_add]
    congr 2
    funext r
    simp only [Finset.sum_apply,readWord]
  error := fun _ => le_rfl
  at_u := fun i => by simp only [id_eq,letter, Bool.false_eq_true,↓reduceIte]; linarith [hh i]
  at_v := fun _ => le_rfl
  different := fun _ => Bool.false_ne_true

lemma cube_matrix (P : (I → Bool) → ℝ) (s : I → ℝ) (hn : ∀ x, 0 ≤ P x)
    (h1 : ∑ x, P x = 1) (hs : ∀ i, 0 ≤ s i) (hh : ∀ i, s i ≤ 1 / 2) :
    (cube K P s hn h1 hs hh).matrix = evaluations K I := by
  ext r i
  simp [cube, Comparison.matrix, evaluations]

end
end PhasePrices.RankTransport
