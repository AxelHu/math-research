import CircleLists.Ordered.Decomposition

/-! Support sets become coordinate projections. Pointwise list multiplicity controls their sum. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z I : Type*}

def Supported (S : Finset Z) (A : Matrix Z Z ℂ) :=
  ∀ ⦃z y⦄, A z y ≠ 0 → z ∈ S ∧ y ∈ S

theorem Supported.normal {S : I → Finset Z} {F : I → Matrix Z Z ℂ}
    (h : ∀ i, Supported (S i) (F i)) (r : ℝ) (i : I) :
    Supported (S i) (CircleLists.Ordered.normal r F i) := by
  intro z y he
  apply h i
  intro hz
  apply he
  rw [CircleLists.Ordered.normal,Matrix.smul_apply,hz,Complex.real_smul,mul_zero]

def hits [Fintype I] (S : I → Finset Z) (z : Z) :=
  (univ.filter fun i => z ∈ S i).card

variable [DecidableEq Z]

def box (S : Finset Z) := diagonal fun z => if z ∈ S then (1:ℂ) else 0

theorem box_hermitian (S : Finset Z) : (box S).IsHermitian := by
  unfold box
  rw [Matrix.IsHermitian,diagonal_conjTranspose]
  congr 1
  ext i
  simp

theorem boxes_le [Fintype I] {S : I → Finset Z} {L : ℝ} (h : ∀ z, (hits S z : ℝ) ≤ L) :
    ∑ i, box (S i) ≤ L • (1 : Matrix Z Z ℂ) := by
  let v (z : Z) := ((L-(hits S z:ℝ):ℝ):ℂ)
  have hn : 0 ≤ v := fun z => Complex.zero_le_real.mpr (sub_nonneg.mpr (h z))
  rw [Matrix.le_iff]
  convert PosSemidef.diagonal hn using 1
  ext z y
  rw [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply]
  by_cases he : z = y
  · subst y
    simp only [box,diagonal_apply_eq,Matrix.one_apply_eq,Complex.real_smul,
      mul_one,sum_boole,v,hits,Complex.ofReal_sub,Complex.ofReal_natCast]
    congr 3
    ext i
    simp
  · simp [he,box]

variable [Fintype Z]

theorem box_square (S : Finset Z) : box S * box S = box S := by
  rw [box,diagonal_mul_diagonal]
  congr 1
  funext z
  split <;> simp

theorem Supported.left {S : Finset Z} {A : Matrix Z Z ℂ} (h : Supported S A) :
    box S * A = A := by
  ext z y
  rw [box,diagonal_mul]
  by_cases he : A z y = 0
  · simp [he]
  · rw [if_pos (h he).1,one_mul]

theorem Supported.right {S : Finset Z} {A : Matrix Z Z ℂ} (h : Supported S A) :
    A * box S = A := by
  ext z y
  rw [box,mul_diagonal]
  by_cases he : A z y = 0
  · simp [he]
  · rw [if_pos (h he).2,mul_one]

end CircleLists.Ordered
