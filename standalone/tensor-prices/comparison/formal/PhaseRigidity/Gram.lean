module

public import PhaseRigidity.Matrix
public import PhaseDetection.Mixing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Scalar Gram matrices in even and odd dimensions

Over a finite field every scalar is a sum of two squares. The resulting
two-by-two block produces every nonzero scalar multiplier in even
dimension. In odd dimension the determinant detects the square class.
-/

namespace PhaseRigidity

open Matrix

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I]

/-- Scaled coordinate isometry for the standard bilinear form. -/
def Gram (A : Matrix I I F) (a : Fˣ) : Prop := A.transpose * A = (a : F) • (1 : Matrix I I F)

variable {A : Matrix I I F} {a : Fˣ}

theorem Gram.determinant (h : Gram A a) : A.det ^ 2 = (a : F) ^ Fintype.card I := by
  have he := congrArg Matrix.det h
  rwa [det_mul,det_transpose,← pow_two,det_smul,det_one,mul_one] at he

theorem Gram.unit (h : Gram A a) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have he := h.determinant
  rw [hz,zero_pow (by decide)] at he
  exact pow_ne_zero _ a.ne_zero he.symm

theorem Gram.square (h : Gram A a) (ho : Odd (Fintype.card I)) : IsSquare a := by
  obtain ⟨m,he⟩ := ho
  let d := ((Matrix.isUnit_iff_isUnit_det _).mp h.unit).unit
  refine ⟨d / a ^ m,?_⟩
  apply Units.ext
  have hd : (d : F) = A.det := rfl
  have hpow := h.determinant
  rw [he,pow_succ (a : F),Nat.mul_comm 2 m,pow_mul] at hpow
  rw [Units.val_mul,Units.val_div_eq_div_val,hd,← pow_two,div_pow,hpow]
  simp only [Units.val_pow_eq_pow_val]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ a.ne_zero))).symm

theorem Gram.pull {J : Type*} [Fintype J] [DecidableEq J] (h : Gram A a) (e : J ≃ I) :
    Gram (A.submatrix e e) a := by
  rw [Gram,transpose_submatrix,submatrix_mul_equiv,h,submatrix_smul]
  exact congrArg (fun B : Matrix J J F => (a : F) • B) (submatrix_one_equiv e)

theorem Gram.repeat_block (h : Gram A a) (J : Type*) [Fintype J] [DecidableEq J] :
    Gram (kroneckerMap (· * ·) A (1 : Matrix J J F)) a := by
  rw [Gram,← kroneckerMap_transpose,transpose_one,← mul_kronecker_mul,h,one_mul,
    smul_kronecker,one_kronecker_one]

theorem gram_two [Fintype F] (a : Fˣ) : ∃ A : Matrix (Fin 2) (Fin 2) F, Gram A a := by
  obtain ⟨x,y,h⟩ := PhaseDetection.Mixing.sum_two_squares (a : F)
  refine ⟨!![x,y;-y,x],?_⟩
  rw [Gram,← h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem gram_even [Fintype F] (a : Fˣ) (he : Even (Fintype.card I)) :
    ∃ A : Matrix I I F, Gram A a := by
  obtain ⟨A,h⟩ := gram_two a
  obtain ⟨m,he⟩ := he
  let e : I ≃ Fin 2 × Fin m := Fintype.equivOfCardEq (by simp [he,two_mul])
  exact ⟨_,(h.repeat_block (Fin m)).pull e⟩

end PhaseRigidity
