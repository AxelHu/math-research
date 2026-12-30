module
public import PriceChain.Shape

@[expose] public section

/-!
# Matrix inputs

The columns of the invertible comparison matrix are the images
of the source basis. The auxiliary matrices are arbitrary, with no
symmetry, regularity or invertibility conditions.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

open scoped Matrix

variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}

def reversal (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  LinearMap.BilinForm.toMatrix' (base K n 0)

def jordan (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  LinearMap.toMatrix' (shift K n)

lemma reversal_apply (i j : Fin n) :
    reversal K n i j = if i.val+j.val+1 = n then 1 else 0 := by
  rw [reversal,LinearMap.BilinForm.toMatrix'_apply,base_entry,Nat.add_zero n,one_mul]

lemma jordan_apply (i j : Fin n) :
    jordan K n i j = if i.val+1 = j.val then 1 else 0 := by
  rw [jordan,LinearMap.toMatrix'_apply]
  change (if h : i.val+1 < n then Pi.single (M := fun _ => K) j 1 (⟨_,h⟩ : Fin n) else 0) =
    if i.val+1 = j.val then (1 : K) else 0
  split
  · simp only [Pi.single_apply,Fin.ext_iff]
  exact (ite_eq_right (by omega)).symm

lemma next_matrix (k : ℕ) :
    LinearMap.BilinForm.toMatrix' (base K n (k+1)) =
      LinearMap.BilinForm.toMatrix' (base K n k) * jordan K n := by
  have he : base K n (k+1) = (base K n k).comp LinearMap.id (shift K n) :=
    LinearMap.ext fun x => LinearMap.ext fun y => (base_shift k x y).symm
  rw [he,LinearMap.BilinForm.toMatrix'_comp,LinearMap.toMatrix'_id,
    Matrix.transpose_one,one_mul]
  rfl

lemma twisted_zero : LinearMap.BilinForm.toMatrix' (twist K n 0) =
    reversal K n * (1 + jordan K n) := by
  rw [twist,map_add,next_matrix 0,mul_add,mul_one]
  rfl

lemma twisted_one : LinearMap.BilinForm.toMatrix' (twist K n 1) =
    reversal K n * (1 + jordan K n) * jordan K n := by
  rw [← twisted_zero,twist,twist,map_add,map_add,next_matrix 1,add_mul,next_matrix 0]

def diagonalBlock (A : Matrix (Fin n) (Fin n) K) (C : Matrix I I K) :=
  Matrix.fromBlocks A 0 0 C

def Comparison (A : Matrix (Fin n) (Fin n) K) (C D G H : Matrix I I K) : Prop :=
  ∃ M : (Matrix (Fin n ⊕ I) (Fin n ⊕ I) K)ˣ,
    M.valᵀ * diagonalBlock A G * M.val = diagonalBlock (reversal K n) C ∧
    M.valᵀ * diagonalBlock (A * jordan K n) H * M.val =
      diagonalBlock (reversal K n * jordan K n) D

abbrev totalBasis (K I : Type*) [Field K] [Fintype I] [DecidableEq I] (n : ℕ) :=
  (Pi.basisFun K (Fin n)).prod (Pi.basisFun K I)

lemma block_form_eq (A B : Form K (Vec K n)) (C G : Matrix I I K)
    (M : Matrix (Fin n ⊕ I) (Fin n ⊕ I) K)
    (h : Mᵀ * diagonalBlock (LinearMap.BilinForm.toMatrix' B) G * M =
      diagonalBlock (LinearMap.BilinForm.toMatrix' A) C) :
    let f := Matrix.toLin (totalBasis K I n) (totalBasis K I n) M
    ∀ x y, block B (Matrix.toBilin' G) (f x) (f y) = block A (Matrix.toBilin' C) x y := by
  intro f
  have hh : (block B (Matrix.toBilin' G)).comp f f = block A (Matrix.toBilin' C) := by
    apply (LinearMap.BilinForm.toMatrix (totalBasis K I n)).injective
    rw [LinearMap.BilinForm.toMatrix_comp (totalBasis K I n),show
      LinearMap.toMatrix (totalBasis K I n) (totalBasis K I n) f = M from
        LinearMap.toMatrix_toLin _ _ _]
    simp only [totalBasis,block_matrix,LinearMap.BilinForm.toMatrix_basisFun,
      LinearMap.BilinForm.toMatrix'_toBilin']
    exact h
  exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun hh x) y

variable {C D G H : Matrix I I K} {A : Matrix (Fin n) (Fin n) K}

theorem Comparison.apply (h : Comparison A C D G H)
    {U V : Form K (Vec K n)} (hu : LinearMap.BilinForm.toMatrix' U = A)
    (hv : LinearMap.BilinForm.toMatrix' V = A * jordan K n) :
    Congruent (block (base K n 0) (Matrix.toBilin' C)) (block (base K n 1) (Matrix.toBilin' D))
      (block U (Matrix.toBilin' G)) (block V (Matrix.toBilin' H)) := by
  obtain ⟨M,h₁,h₂⟩ := h
  exact ⟨Matrix.toLinOfInv (totalBasis K I n) (totalBasis K I n) M.val_inv M.inv_val,
    block_form_eq _ _ C G M.val (by rw [hu]; exact h₁),
    block_form_eq _ _ D H M.val (by rw [hv,next_matrix 0]; exact h₂)⟩

theorem matrix_fixed [Finite K] [CharP K 2]
    (h : Comparison (reversal K n * (1 + jordan K n)) C D C D) :
    n * (n-1) / 2 ≤ Fintype.card I := by
  simpa only [finrank_pi] using pencil_fixed (h.apply twisted_zero twisted_one)

theorem matrix_moving [Finite K] [CharP K 2]
    (h : Comparison (reversal K n * (1 + jordan K n)) C D G H) :
    n-1 ≤ Fintype.card I := by
  simpa only [finrank_pi] using (pencil_different (h.apply twisted_zero twisted_one)).1

theorem Comparison.scaled {ν : K} (h : Comparison (ν • reversal K n) C D G H) :
    Scaled (base K n) ν (Matrix.toBilin' C) (Matrix.toBilin' D)
        (Matrix.toBilin' G) (Matrix.toBilin' H) :=
  h.apply (U := ν • base K n 0) (V := ν • base K n 1)
    (by rw [map_smul]; rfl) (by rw [map_smul,next_matrix 0,smul_mul_assoc]; rfl)

theorem matrix_nonsquare {ν : K} (hn : 0 < n) (hv : ¬ IsSquare ν)
    (h : Comparison (ν • reversal K n) C D G H) :
    (C ≠ G ∨ D ≠ H) ∧ n ≤ Fintype.card I := by
  constructor
  · by_contra! hh
    rw [hh.1,hh.2] at h
    exact nonsquare_fixed hn hv h.scaled
  simpa only [finrank_pi] using (nonsquare_different hn hv h.scaled).1

end
end PhasePrices.Chain
