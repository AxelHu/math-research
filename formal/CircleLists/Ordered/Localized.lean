import CircleLists.Ordered.Schur

/-! Localized errors are controlled by the actual weighted overlap of their supports. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped Matrix.Norms.L2Operator

variable {Z I : Type*} [DecidableEq Z]

theorem push_box [Fintype Z] (S : Finset Z) (M : ℝ) :
    box S * (M • (1 : Matrix Z Z ℂ)) * box S = M • box S := by
  have hl : box S * (M • (1 : Matrix Z Z ℂ)) = M • (box S * 1) :=
    Matrix.mul_smul _ _ _
  have hr : (M • box S) * box S = M • (box S * box S) :=
    Matrix.smul_mul _ _ _
  rw [hl,Matrix.mul_one,hr,box_square]

theorem supported_le [Fintype Z] {A : Matrix Z Z ℂ} {S : Finset Z} {M : ℝ}
    (h : A.IsHermitian) (hs : Supported S A) (hM : ‖A‖ ≤ M) : A ≤ M • box S := by
  have ha : A ≤ M • (1 : Matrix Z Z ℂ) := scalar_of_norm h hM
  have he := congruence ha (box S)
  rw [(box_hermitian S).eq,hs.left,hs.right,push_box] at he
  exact he

variable [Fintype I]

def loadAt (S : I → Finset Z) (u : I → ℝ) (z : Z) : ℝ :=
  ∑ i, if z ∈ S i then u i else 0

theorem weighted_boxes {S : I → Finset Z} {u : I → ℝ} {B : ℝ}
    (h : ∀ z, loadAt S u z ≤ B) :
    (∑ i, u i • box (S i)) ≤ B • (1 : Matrix Z Z ℂ) := by
  let v (z : Z) := ((B-loadAt S u z:ℝ):ℂ)
  have hn : 0 ≤ v := fun z => Complex.zero_le_real.mpr (sub_nonneg.mpr (h z))
  rw [Matrix.le_iff]
  convert PosSemidef.diagonal hn using 1
  ext z y
  rw [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply]
  by_cases he : z = y
  · subst y
    rw [Matrix.one_apply_eq,diagonal_apply_eq,Complex.real_smul,mul_one]
    unfold v loadAt
    rw [Complex.ofReal_sub,Complex.ofReal_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Matrix.smul_apply,box,diagonal_apply_eq,Complex.real_smul]
    split <;> simp
  · rw [Matrix.one_apply_ne he,diagonal_apply_ne _ he]
    have hh : ∀ i, (u i • box (S i)) z y = 0 := by
      intro i
      rw [Matrix.smul_apply,box,diagonal_apply_ne _ he,Complex.real_smul,mul_zero]
    rw [sum_eq_zero (fun i _ => hh i),Complex.real_smul,mul_zero,sub_zero]

theorem local_errors [Fintype Z] {S : I → Finset Z} {F : I → Matrix Z Z ℂ}
    {u : I → ℝ} {B : ℝ} (h : ∀ i, (F i).IsHermitian)
    (hs : ∀ i, Supported (S i) (F i)) (hu : ∀ i, ‖F i‖ ≤ u i)
    (hb : ∀ z, loadAt S u z ≤ B) :
    (∑ i, F i) ≤ B • (1 : Matrix Z Z ℂ) :=
  (sum_le_sum (fun i _ => supported_le (h i) (hs i) (hu i))).trans (weighted_boxes hb)

end CircleLists.Ordered
