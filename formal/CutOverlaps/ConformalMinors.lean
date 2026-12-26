import CutOverlaps.PlaceSelectBasic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Module

/-! At a single absolute value the two words only need one common
expanding exterior vector in each large gap. It need not be decomposable,
and the vectors at different cuts need not come from nested flags.
The first determinant identity controls the residual, the second
constructs bounded preimages of the amount removed from that residual. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

abbrev Op (ι : Type*) := Matrix ι ι ℂ
abbrev Col (ι : Type*) := ι → ℂ
abbrev Row (ι : Type*) (k : ℕ) := Fin k → ι
abbrev Cloud (ι : Type*) (k : ℕ) := Row ι k → ℂ

def minor (B : Op ι) (I J : Row ι k) : ℂ := (B.submatrix I J).det

def front (a : ι) (I : Row ι k) : Row ι (k+1) := Fin.cons a I

def erase (I : Row ι (k+1)) (i : Fin (k+1)) : Row ι k := I ∘ i.succAbove

def move (I : Row ι k) (a : ι) (i : Fin k) : Row ι k := erase (front a I) i.succ

variable (B : Op ι)

theorem move_eq (a : ι) (I : Row ι (k+1)) (i : Fin (k+1)) :
    move I a i = front a (erase I i) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [move,front,erase,Fin.succAbove]
  | succ j => simp [move,front,erase,Fin.succ_succAbove_succ]

theorem augment (a b : ι) (I J : Row ι k) :
    minor B (front a I) (front b J) =
      B a b * minor B I J -
        ∑ i, (-1:ℂ)^i.val * B (I i) b * minor B (move I a i) J := by
  rw [minor,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Matrix.submatrix_apply,
    Matrix.submatrix_submatrix,Fin.succAbove_zero,Fin.val_succ,pow_succ]
  have e (u : ι) (X : Row ι k) : front u X ∘ Fin.succ = X := by
    funext j
    simp [front]
  have z (u : ι) (X : Row ι k) : front u X 0 = u := by simp [front]
  have s (u : ι) (X : Row ι k) (j : Fin k) : front u X j.succ = X j := by simp [front]
  simp only [e,z,s,minor,move,erase,sub_eq_add_neg,←Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem exchange (a : ι) (I J : Row ι (k+1)) (i : Fin (k+1)) :
    minor B (move I a i) J =
      ∑ j, (-1:ℂ)^j.val * B a (J j) * minor B (erase I i) (erase J j) := by
  rw [move_eq,minor,Matrix.det_succ_row_zero]
  have e : front a (erase I i) ∘ Fin.succ = erase I i := by
    funext j
    simp [front]
  have z : front a (erase I i) 0 = a := by simp [front]
  simp only [Matrix.submatrix_submatrix,e,Matrix.submatrix_apply,z,minor]
  rfl

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

theorem expansion (B : Op ι) (I J : Row ι k) :
    minor B I J = ∑ σ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ i, B (I (σ i)) (J i) := by
  rw [minor,Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]

variable [Fintype ι] (B C : Op ι)

theorem right (I J : Row ι k) :
    minor (B*C) I J = ∑ K : Row ι k, minor B I K * ∏ i, C (K i) (J i) := by
  simp only [expansion,Matrix.mul_apply,Fintype.prod_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib,mul_assoc]

theorem each_row (I J : Row ι k) (σ : Equiv.Perm (Fin k)) :
    ∑ K : Row ι k, minor B I K *
      (((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ i, C (K (σ i)) (J i)) = minor (B*C) I J := by
  symm
  rw [right,←Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl ι))]
  refine Finset.sum_congr rfl fun K _ => ?_
  have h : minor B I (K ∘ σ) = ((Equiv.Perm.sign σ : ℤ):ℂ) * minor B I K :=
    Matrix.det_permute' σ (B.submatrix I K)
  have e : (σ.symm.arrowCongr (Equiv.refl ι)) K = K ∘ σ := rfl
  rw [e,h]
  simp only [Function.comp_apply]
  ring

theorem binet (I J : Row ι k) :
    ∑ K : Row ι k, minor B I K * minor C K J =
      (k.factorial : ℂ) * minor (B*C) I J := by
  simp_rw [expansion C,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [each_row B C I J]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

def Bound {α : Type*} (v : Place) (x : α → ℂ) (R : ℝ) : Prop :=
  ∀ i, v (x i) ≤ R

def Sizes (v : Place) (B : Op ι) (s : ℕ → ℝ) : Prop :=
  ∀ k, ∀ I J : Row ι k, v (minor B I J) ≤ s k

variable {v : Place} {U V : ℝ} {x y : Col ι} {s : ℕ → ℝ} {B C : Op ι}

theorem Bound.add (hx : Bound v x U) (hy : Bound v y V) : Bound v (x+y) (U+V) :=
  fun i => (v.add_le _ _).trans (add_le_add (hx i) (hy i))

theorem Bound.sub (hx : Bound v x U) (hy : Bound v y V) : Bound v (x-y) (U+V) := by
  intro i
  rw [Pi.sub_apply,sub_eq_add_neg]
  refine (v.add_le _ _).trans (add_le_add (hx i) ?_)
  rw [v.map_neg]
  exact hy i

theorem Bound.weaken (hx : Bound v x U) (h : U ≤ V) : Bound v x V :=
  fun i => (hx i).trans h

theorem single_bound (v : Place) (a : ι) : Bound v (Pi.single a 1 : Col ι) 1 := by
  intro i
  rw [Pi.single_apply]
  split <;> simp

theorem sum_limit {α : Type*} [Fintype α] {f : α → ℂ} (h : Bound v f U) :
    v (∑ a, f a) ≤ (Fintype.card α:ℝ) * U := by
  refine (v.sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end CutOverlaps.PlaceSelect.Flags
end

/-! Uniform escape at a fixed number of polynomial tests and a fixed homogeneous length. No choice of absolute value occurs in this interface. -/

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

open scoped Classical

variable {A : Type*} [Fintype ι]

def SO (M : Op ι) : Prop := Mᵀ * M = 1 ∧ M.det = 1

def read (f : A → Op ι) (w : List A) := (w.map f).prod

def evalP (p : MvPolynomial (ι × ι) ℂ) (M : Op ι) : ℂ :=
  MvPolynomial.eval (fun ij => M ij.1 ij.2) p

def Dense (f : A → Op ι) (g : ℕ) : Prop :=
  ∀ t r : ℕ, ∃ N : ℕ, ∀ n ≥ N, g ∣ n →
    ∀ p : Fin r → MvPolynomial (ι × ι) ℂ,
      (∀ j, (p j).totalDegree ≤ t) →
      (∀ j, ∃ M : Op ι, SO M ∧ evalP (p j) M ≠ 0) →
      ∃ w : List A, w.length = n ∧ SO (read f w) ∧
        ∀ j, evalP (p j) (read f w) ≠ 0

theorem read_nil (f : A → Op ι) : read f [] = 1 := rfl

theorem read_cons (f : A → Op ι) (a : A) (w : List A) :
    read f (a::w) = f a * read f w := rfl

theorem read_append (f : A → Op ι) (u w : List A) :
    read f (u ++ w) = read f u * read f w := by
  simp [read]

theorem SO.mul {M N : Op ι} (m : SO M) (n : SO N) : SO (M * N) := by
  refine ⟨?_,by rw [det_mul,m.2,n.2,one_mul]⟩
  rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Mᵀ,m.1,one_mul,n.1]

theorem SO.one : SO (1 : Op ι) := ⟨by simp,by simp⟩

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] (B : Op ι)

def image (u : Cloud ι k) (I : Row ι k) := ∑ J, u J * minor B I J

def portion (I : Row ι k) (z : Cloud ι k) (y : Col ι) (a : ι) :=
  ∑ i : Fin k, (-1:ℂ)^i.val * y (I i) * z (move I a i)

def pull (I : Row ι (k+1)) (u : Cloud ι (k+1)) (y : Col ι) : Col ι :=
  ∑ i : Fin (k+1), ∑ J : Row ι (k+1), ∑ j : Fin (k+1),
    ((-1:ℂ)^i.val * y (I i) * u J * (-1:ℂ)^j.val * minor B (erase I i) (erase J j)) •
      (Pi.single (J j) 1 : Col ι)

theorem pull_eq (I : Row ι (k+1)) (u : Cloud ι (k+1)) (y : Col ι) :
    B *ᵥ pull B I u y = portion I (image B u) y := by
  ext a
  simp only [pull,Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_single_one,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,portion,image,
    exchange,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

theorem residual_column (I : Row ι k) (u : Cloud ι k) (a b : ι) :
    ∑ J, u J * minor B (front a I) (front b J) =
      B a b * image B u I - portion I (image B u) (B.col b) a := by
  simp only [augment,mul_sub,Finset.sum_sub_distrib,portion,image,Matrix.col_apply,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun J _ => by ring
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => by ring

theorem residual (I : Row ι k) (u : Cloud ι k) (center : image B u I = 1)
    (x : Col ι) (a : ι) :
    (B *ᵥ x - portion I (image B u) (B *ᵥ x)) a =
      ∑ b, x b * ∑ J, u J * minor B (front a I) (front b J) := by
  simp only [residual_column,center,mul_one,mul_sub,Finset.sum_sub_distrib,
    Pi.sub_apply,Matrix.mulVec,dotProduct,Matrix.col_apply,portion]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable (B : Op ι) (I : Row ι (k+1)) (W : Matrix ι (Fin (k+1)) ℂ)

def blend (s : Finset (Fin (k+1))) (U J : Row ι (k+1)) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Matrix.of fun i j => if i ∈ s then ∑ r, W (U i) r * B (I r) (J j)
    else B (U i) (J j)

theorem empty (U J : Row ι (k+1)) :
    (blend B I W ∅ U J).det = minor B U J := by
  have e : blend B I W ∅ U J = B.submatrix U J := by
    ext i j
    simp [blend]
  rw [e]
  rfl

theorem complete (U J : Row ι (k+1)) :
    (blend B I W Finset.univ U J).det = (W.submatrix U id).det * minor B I J := by
  have e : blend B I W Finset.univ U J = W.submatrix U id * B.submatrix I J := by
    ext i j
    simp [blend,Matrix.mul_apply]
  rw [e,Matrix.det_mul]
  rfl

theorem blend_row {s : Finset (Fin (k+1))} {i : Fin (k+1)} (hi : i ∉ s)
    (U J : Row ι (k+1)) :
    (blend B I W (insert i s) U J).det =
      ∑ r, W (U i) r * (blend B I W s (Function.update U i (I r)) J).det := by
  have mid (r j : Fin (k+1)) :
      (blend B I W s (Function.update U i (I r)) J).submatrix i.succAbove j.succAbove =
        (blend B I W (insert i s) U J).submatrix i.succAbove j.succAbove := by
    ext a b
    simp [blend,Fin.succAbove_ne,Function.update_of_ne]
  have row (r j : Fin (k+1)) :
      blend B I W s (Function.update U i (I r)) J i j = B (I r) (J j) := by
    simp [blend,hi]
  have top (j : Fin (k+1)) :
      blend B I W (insert i s) U J i j = ∑ r, W (U i) r * B (I r) (J j) := by
    simp [blend]
  simp only [Matrix.det_succ_row _ i,mid,row,top,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring

theorem update_row (U J : Row ι (k+1)) (i : Fin (k+1)) :
    minor B U J - ∑ r, W (U i) r * minor B (Function.update U i (I r)) J =
      ∑ j : Fin (k+1), (-1:ℂ)^(i.val+j.val) *
        (B (U i) (J j) - ∑ r, W (U i) r * B (I r) (J j)) *
        minor B (erase U i) (erase J j) := by
  have e (r : Fin (k+1)) : Function.update U i (I r) ∘ i.succAbove = U ∘ i.succAbove := by
    funext a
    simp [Fin.succAbove_ne,Function.update_of_ne]
  simp only [minor,Matrix.det_succ_row _ i,Matrix.submatrix_submatrix,
    Matrix.submatrix_apply,e,Function.update_self,erase,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun r j => W (U i) r * _),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] [Nonempty ι] {B C : Op ι} {v : Place}

def peak (v : Place) (B : Op ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : ι × ι => v (B z.1 z.2))

theorem peak_eq (v : Place) (B : Op ι) : ∃ i j, peak v B = v (B i j) := by
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_mem_eq_sup'
    Finset.univ_nonempty (fun z : ι × ι => v (B z.1 z.2))
  exact ⟨i,j,h⟩

theorem peak_le {r : ℝ} : peak v B ≤ r ↔ ∀ i j, v (B i j) ≤ r := by
  simp [peak,Finset.sup'_le_iff]

theorem entry (v : Place) (B : Op ι) (i j : ι) : v (B i j) ≤ peak v B :=
  peak_le.mp le_rfl i j

theorem peak_nonneg (v : Place) (B : Op ι) : 0 ≤ peak v B := by
  obtain ⟨i,j,h⟩ := peak_eq v B
  exact h.symm ▸ v.nonneg _

theorem peak_eq_zero : peak v B = 0 ↔ B = 0 := by
  constructor
  · intro h
    ext i j
    exact v.eq_zero.mp (le_antisymm ((entry v B i j).trans_eq h) (v.nonneg _))
  rintro rfl
  obtain ⟨_,_,h⟩ := peak_eq v (0 : Op ι)
  simpa using h

theorem peak_pos : 0 < peak v B ↔ B ≠ 0 :=
  (peak_nonneg _ _).lt_iff_ne.trans (ne_comm.trans (not_congr peak_eq_zero))

theorem peak_add (v : Place) (B C : Op ι) : peak v (B+C) ≤ peak v B + peak v C :=
  peak_le.mpr fun i j => (v.add_le _ _).trans (add_le_add (entry v B i j) (entry v C i j))

theorem peak_mul (v : Place) (B C : Op ι) :
    peak v (B*C) ≤ Fintype.card ι * (peak v B * peak v C) := by
  apply peak_le.mpr
  intro i j
  rw [Matrix.mul_apply]
  apply sum_limit
  intro t
  simp only [map_mul]
  exact mul_le_mul (entry v B i t) (entry v C t j) (v.nonneg _) (peak_nonneg _ _)

theorem peak_smul (v : Place) (a : ℂ) (B : Op ι) : peak v (a • B) = v a * peak v B := by
  refine le_antisymm (peak_le.mpr fun i j => ?_) ?_
  · rw [Matrix.smul_apply,smul_eq_mul,map_mul]
    exact mul_le_mul_of_nonneg_left (entry v B _ _) (v.nonneg _)
  obtain ⟨i,j,h⟩ := peak_eq v B
  rw [h,←map_mul]
  exact entry v (a • B) i j

theorem peak_one (v : Place) : peak v (1 : Op ι) = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine le_antisymm (peak_le.mpr fun a b => ?_) (by simpa using entry v (1 : Op ι) i i)
  rw [Matrix.one_apply]
  split <;> simp

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] {v : Place} {U V : ℝ} {x y : Col ι} {s : ℕ → ℝ}
    {B C : Op ι} {u : Cloud ι (k+1)}

def pulls (d k : ℕ) := (k+1:ℝ)*d^(k+1)*(k+1)

def remains (d k : ℕ) := (d:ℝ)*d^(k+1)

theorem pull_limit (I : Row ι (k+1)) (hb : Sizes v B s) (hu : Bound v u U)
    (hy : Bound v y V) :
    Bound v (pull B I u y) (pulls (Fintype.card ι) k * (V*U*s k)) := by
  intro a
  simp only [pull,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let t := V*U*s k
  let p := (Fintype.card (Fin (k+1)):ℝ)
  let q := (Fintype.card (Row ι (k+1)):ℝ)
  refine le_trans (b := p * (q * (p * t))) ?_ (le_of_eq ?_)
  · apply sum_limit
    intro i
    apply sum_limit
    intro J
    apply sum_limit
    intro j
    simp only [map_mul,map_pow,v.map_neg,map_one,one_pow,one_mul,mul_one]
    refine (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (v.nonneg _) (v.nonneg _)) (v.nonneg _)) (single_bound v (J j) a)).trans ?_
    exact mul_le_mul
      (mul_le_mul (hy (I i)) (hu J) (v.nonneg _) ((v.nonneg _).trans (hy (I i))))
      (hb k _ _) (v.nonneg _)
      (mul_nonneg ((v.nonneg _).trans (hy (I i))) ((v.nonneg _).trans (hu J)))
  simp only [p,q,t,pulls,Row,Fintype.card_fun,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow]
  ring

theorem residual_limit (I : Row ι (k+1)) (hb : Sizes v B s) (hu : Bound v u U)
    (center : image B u I = 1) (hx : Bound v x V) :
    Bound v (B *ᵥ x - portion I (image B u) (B *ᵥ x))
      (remains (Fintype.card ι) k * (V*U*s (k+2))) := by
  intro a
  rw [residual B I u center x a]
  simp only [Finset.mul_sum]
  let t := V*U*s (k+2)
  let q := (Fintype.card (Row ι (k+1)):ℝ)
  refine le_trans (b := (Fintype.card ι:ℝ) * (q * t)) ?_ (le_of_eq ?_)
  · apply sum_limit
    intro b
    apply sum_limit
    intro J
    dsimp only
    rw [←mul_assoc,map_mul,map_mul]
    exact mul_le_mul
      (mul_le_mul (hx b) (hu J) (v.nonneg _) ((v.nonneg _).trans (hx b)))
      (hb (k+2) _ _) (v.nonneg _)
      (mul_nonneg ((v.nonneg _).trans (hx b)) ((v.nonneg _).trans (hu J)))
  simp only [q,t,remains,Row,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  ring

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable {v : Place} {B : Op ι} {I : Row ι (k+1)}
    {W : Matrix ι (Fin (k+1)) ℂ} {s : ℕ → ℝ} {R : ℝ}

def errors (k : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => (k+1:ℝ) + (k+1:ℝ)*errors k m

theorem errors_nonneg (k m : ℕ) : 0 ≤ errors k m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [errors]; positivity

theorem row_error (size : Sizes v B s) (near : ∀ a b,
    v (B a b - ∑ r, W a r * B (I r) b) ≤ R) (U J : Row ι (k+1)) (i : Fin (k+1)) :
    v (minor B U J - ∑ r, W (U i) r * minor B (Function.update U i (I r)) J) ≤
      (k+1:ℝ)*(R*s k) := by
  rw [update_row]
  suffices h : v (∑ j : Fin (k+1), (-1:ℂ)^(i.val+j.val) *
      (B (U i) (J j) - ∑ r, W (U i) r * B (I r) (J j)) * minor B (erase U i) (erase J j)) ≤
      (Fintype.card (Fin (k+1)):ℝ)*(R*s k) by simpa using h
  apply sum_limit
  intro j
  simp only [map_mul,map_pow,v.map_neg,map_one,one_pow,one_mul]
  exact mul_le_mul (near _ _) (size k _ _) (v.nonneg _)
    ((v.nonneg _).trans (near (U i) (J j)))

theorem mixed (size : Sizes v B s) (near : ∀ a b,
    v (B a b - ∑ r, W a r * B (I r) b) ≤ R)
    (bounded : ∀ a i, v (W a i) ≤ 1)
    (t : Finset (Fin (k+1))) (U J : Row ι (k+1)) :
    v (minor B U J - (blend B I W t U J).det) ≤ errors k t.card * (R*s k) := by
  induction t using Finset.induction_on generalizing U with
  | empty => simp [empty,errors]
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi,errors,add_mul,blend_row _ _ _ hi,mul_assoc]
    apply (v.sub_le _ _ _).trans
    refine add_le_add (row_error size near U J i) ?_
    rw [←Finset.sum_sub_distrib]
    refine le_trans (b := (Fintype.card (Fin (k+1)):ℝ) * (errors k t.card * (R*s k))) ?_
      (by simp)
    apply sum_limit
    intro r
    dsimp only
    rw [←mul_sub,map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (bounded _ _)).trans (ih _)

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

variable [Fintype ι] [Nonempty ι] {B C : Op ι} {v : Place}

variable {x y : Col ι}

def height (v : Place) (x : Col ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => v (x i))

theorem height_eq (v : Place) (x : Col ι) : ∃ i, height v x = v (x i) := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z : ι => v (x z))
  exact ⟨i,h⟩

theorem height_le {r : ℝ} : height v x ≤ r ↔ Bound v x r := by
  simp [height,Bound,Finset.sup'_le_iff]

theorem coordinate (v : Place) (x : Col ι) (i : ι) : v (x i) ≤ height v x :=
  height_le.mp le_rfl i

theorem height_nn (v : Place) (x : Col ι) : 0 ≤ height v x := by
  obtain ⟨i,h⟩ := height_eq v x
  exact h.symm ▸ v.nonneg _

theorem height_zero : height v x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact v.eq_zero.mp (le_antisymm ((coordinate v x i).trans_eq h) (v.nonneg _))
  rintro rfl
  obtain ⟨_,h⟩ := height_eq v (0 : Col ι)
  simpa using h

theorem height_pos : 0 < height v x ↔ x ≠ 0 :=
  (height_nn _ _).lt_iff_ne.trans (ne_comm.trans (not_congr height_zero))

theorem height_add (v : Place) (x y : Col ι) :
    height v (x+y) ≤ height v x + height v y :=
  height_le.mpr ((height_le.mp le_rfl).add (height_le.mp le_rfl))

theorem height_sub (v : Place) (x y : Col ι) :
    height v (x-y) ≤ height v x + height v y :=
  height_le.mpr ((height_le.mp le_rfl).sub (height_le.mp le_rfl))

theorem height_smul (v : Place) (a : ℂ) (x : Col ι) :
    height v (a • x) = v a * height v x := by
  refine le_antisymm (height_le.mpr fun i => ?_) ?_
  · rw [Pi.smul_apply,smul_eq_mul,map_mul]
    exact mul_le_mul_of_nonneg_left (coordinate v x _) (v.nonneg _)
  obtain ⟨i,h⟩ := height_eq v x
  rw [h,←map_mul]
  exact coordinate v (a • x) i

theorem height_mul (v : Place) (B : Op ι) (x : Col ι) :
    height v (B *ᵥ x) ≤ Fintype.card ι * (peak v B * height v x) := by
  apply height_le.mpr
  intro i
  rw [Matrix.mulVec,dotProduct]
  apply sum_limit
  intro j
  simp only [map_mul]
  exact mul_le_mul (entry v B i j) (coordinate v x j) (v.nonneg _) (peak_nonneg _ _)

theorem height_dot (v : Place) (x y : Col ι) :
    v (x ⬝ᵥ y) ≤ Fintype.card ι * (height v x * height v y) := by
  rw [dotProduct]
  apply sum_limit
  intro j
  simp only [map_mul]
  exact mul_le_mul (coordinate v x j) (coordinate v y j) (v.nonneg _) (height_nn _ _)

theorem height_peak (v : Place) (x y : Col ι) :
    peak v (vecMulVec x y) = height v x * height v y := by
  apply le_antisymm
  · apply peak_le.mpr
    intro i j
    rw [vecMulVec_apply,map_mul]
    exact mul_le_mul (coordinate v x i) (coordinate v y j) (v.nonneg _) (height_nn _ _)
  obtain ⟨i,h⟩ := height_eq v x
  obtain ⟨j,g⟩ := height_eq v y
  rw [h,g,←map_mul]
  exact entry v (vecMulVec x y) i j

end CutOverlaps.PlaceSelect.Flags
end

noncomputable section
open Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect.Flags

variable {ι : Type*} {k n m : ℕ}

def table (B : Op ι) (k : ℕ) : Op (Row ι k) := Matrix.of fun I J => minor B I J

def wedge (B : Op ι) (k : ℕ) : Op (Row ι k) :=
  ((k.factorial:ℂ)⁻¹) • table B k

theorem table_apply (B : Op ι) (I J : Row ι k) : table B k I J = minor B I J := rfl

variable [Fintype ι] {B C : Op ι} {v : Place}

theorem table_mul (B C : Op ι) (k : ℕ) :
    table B k * table C k = (k.factorial:ℂ) • table (B*C) k := by
  ext I J
  exact binet B C I J

theorem wedge_mul (B C : Op ι) (k : ℕ) :
    wedge (B*C) k = wedge B k * wedge C k := by
  have ne : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [wedge,wedge,wedge,Matrix.smul_mul,Matrix.mul_smul,table_mul,inv_smul_smul₀ ne]

variable [Nonempty ι]

def width (v : Place) (B : Op ι) (k : ℕ) := peak v (table B k)

theorem width_nonneg (v : Place) (B : Op ι) (k : ℕ) : 0 ≤ width v B k := peak_nonneg _ _

theorem size (v : Place) (B : Op ι) : Sizes v B (width v B) :=
  fun k I J => entry v (table B k) I J

theorem largest (v : Place) (B : Op ι) (k : ℕ) : ∃ (I J : Row ι k),
    width v B k = v (minor B I J) := peak_eq _ _

theorem width_zero (v : Place) (B : Op ι) : width v B 0 = 1 := by
  obtain ⟨I,J,h⟩ := largest v B 0
  rw [h,minor,Matrix.det_isEmpty,map_one]

theorem width_last (v : Place) (B : Op ι) (h : Fintype.card ι < k) :
    width v B k = 0 := by
  obtain ⟨I,J,e⟩ := largest v B k
  have rep : ¬Function.Injective I := by
    intro inj
    have lt := Fintype.card_le_of_injective I inj
    rw [Fintype.card_fin] at lt
    exact h.not_ge lt
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp rep
  rw [e,minor,Matrix.det_zero_of_row_eq ne ?_,map_zero]
  exact funext fun l => by simp [eq]

theorem width_pos (v : Place) (inv : B*C = 1) (h : k ≤ Fintype.card ι) :
    0 < width v B k := by
  apply peak_pos.mpr
  intro z
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card ι by rwa [Fintype.card_fin])
  have f := binet B C e e
  have zero (I : Row ι k) : minor B e I = 0 := congrFun (congrFun z e) I
  simp only [zero,zero_mul,Finset.sum_const_zero] at f
  simp only [inv,minor,
    Matrix.submatrix_one_embedding,Matrix.det_one,mul_one] at f
  exact k.factorial_ne_zero (by exact_mod_cast f.symm)

theorem wedge_size (v : Place) (B : Op ι) (k : ℕ) :
    peak v (wedge B k) = (v (k.factorial:ℂ))⁻¹ * width v B k := by
  rw [wedge,peak_smul,map_inv₀,width]

end CutOverlaps.PlaceSelect.Flags
end
