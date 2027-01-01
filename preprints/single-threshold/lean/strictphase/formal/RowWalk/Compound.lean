import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant

/-! # Rectangular exterior coordinates, volumes and the Euclidean realization -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Rectangular

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K] {r : ℕ}

abbrev Sets (I : Type*) (r : ℕ) := ↥(powersetCard I r)
abbrev Space (I : Type*) := EuclideanSpace ℝ I

/-- The rectangular version of the exterior matrix. -/
def compound (r : ℕ) (A : Matrix I J ℝ) : Matrix (Sets I r) (Sets J r) ℝ :=
  LinearMap.toMatrix ((Pi.basisFun ℝ J).exteriorPower r)
    ((Pi.basisFun ℝ I).exteriorPower r) (exteriorPower.map r A.mulVecLin)

theorem compound_mul (r : ℕ) (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    compound r (A * B) = compound r A * compound r B := by
  unfold compound
  rw [mulVecLin_mul,exteriorPower.map_comp,LinearMap.toMatrix_comp _
    ((Pi.basisFun ℝ J).exteriorPower r)]

theorem compound_one (r : ℕ) : compound r (1 : Matrix I I ℝ) = 1 := by
  unfold compound
  rw [mulVecLin_one,exteriorPower.map_id,LinearMap.toMatrix_id]

theorem minor_entry (r : ℕ) (A : Matrix I J ℝ) (s : Sets I r) (t : Sets J r) :
    compound r A s t = det (Matrix.of fun i j ↦
      A (powersetCard.ofFinEmbEquiv.symm s j) (powersetCard.ofFinEmbEquiv.symm t i)) := by
  rw [compound,LinearMap.toMatrix_apply,exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family,exteriorPower.basis_repr_apply,
    exteriorPower.ιMulti_family,exteriorPower.ιMultiDual_apply_ιMulti]
  simp [Module.Basis.coord_apply,Pi.basisFun_repr,mulVec_single]

theorem compound_transpose (r : ℕ) (A : Matrix I J ℝ) :
    compound r Aᵀ = (compound r A)ᵀ := by
  ext s t
  rw [transpose_apply,minor_entry,minor_entry,← det_transpose]
  rfl

def whole (r : ℕ) : Sets (Fin r) r :=
  powersetCard.ofFinEmbEquiv (OrderIso.refl _).toOrderEmbedding

theorem full_minor (A : Matrix (Fin r) (Fin r) ℝ) :
    compound r A (whole r) (whole r) = A.det := by
  rw [minor_entry,whole,Equiv.symm_apply_apply,← det_transpose]
  rfl

def minors (X : Matrix I (Fin r) ℝ) : Space (Sets I r) :=
  WithLp.toLp 2 fun s ↦ compound r X s (whole r)

theorem gram (X : Matrix I (Fin r) ℝ) :
    ‖minors X‖^2 = det (Xᵀ * X) := by
  rw [EuclideanSpace.norm_sq_eq,← full_minor,compound_mul,compound_transpose,
    mul_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [Real.norm_eq_abs,sq_abs,pow_two]
  rfl

theorem minors_mul (A : Matrix I J ℝ) (X : Matrix J (Fin r) ℝ) :
    minors (A * X) = (compound r A).toEuclideanLin (minors X) := by
  rw [minors,compound_mul]
  rfl

end Rectangular

section Hilbert

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] {r : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem realize_mul (A : Matrix I J ℝ) (B : Matrix J K ℝ) :
    (A*B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin :=
  Matrix.toLpLin_mul 2 2 2 A B

theorem realize_one :
    (1 : Matrix I I ℝ).toEuclideanLin = LinearMap.id := Matrix.toLpLin_one 2

theorem realize_det (A : Matrix I I ℝ) :
    A.toEuclideanLin.det = A.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem star_eq (A : Matrix I J ℝ) : Aᴴ = Aᵀ := by ext; simp

theorem realize_inner (A : Matrix I J ℝ) (x : Space J) (y : Space I) :
    inner ℝ (A.toEuclideanLin x) y = inner ℝ x (Aᵀ.toEuclideanLin y) := by
  rw [← star_eq,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (LinearMap.adjoint_inner_right _ _ _).symm

theorem real_injective (A : Matrix I I ℝ) (ha : IsUnit A.det) :
    Function.Injective A.toEuclideanLin := by
  apply Function.LeftInverse.injective (g := (A⁻¹).toEuclideanLin)
  intro x
  change ((A⁻¹).toEuclideanLin.comp A.toEuclideanLin) x = x
  rw [← realize_mul,nonsing_inv_mul A ha,realize_one]
  rfl

/-- Store the transpose of the requested row frame. -/
def Frame (I : Type*) [Fintype I] (r : ℕ) :=
  {X : Matrix I (Fin r) ℝ // Xᵀ * X = 1}

namespace Frame
variable (X : Frame I r)

def mat : Matrix I (Fin r) ℝ := X.val

omit [DecidableEq I] in
theorem orth : X.matᵀ * X.mat = 1 := X.property

def read := X.matᵀ.toEuclideanLin

theorem map_back (x : Space (Fin r)) : X.read (X.mat.toEuclideanLin x) = x := by
  unfold read
  rw [← LinearMap.comp_apply,← realize_mul,X.orth,realize_one]
  rfl

theorem isometry (x : Space (Fin r)) : ‖X.mat.toEuclideanLin x‖ = ‖x‖ := by
  have he : ‖X.mat.toEuclideanLin x‖^2 = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,realize_inner]
    change inner ℝ x (X.read _) = _
    rw [X.map_back,real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem nonexpanding (x : Space I) : ‖X.read x‖ ≤ ‖x‖ := by
  have he : inner ℝ (X.mat.toEuclideanLin (X.read x)) x = ‖X.read x‖^2 := by
    rw [realize_inner]
    exact real_inner_self_eq_norm_sq _
  have h := norm_sub_sq_real (X.mat.toEuclideanLin (X.read x)) x
  rw [X.isometry,he] at h
  nlinarith [norm_nonneg x,sq_nonneg ‖X.mat.toEuclideanLin (X.read x) - x‖]

end Frame

end Hilbert

section Top

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [LinearOrder I] [LinearOrder J] [LinearOrder K] {r : ℕ}

lemma top_unique (s : Sets (Fin r) r) : s = whole r := by
  have h : Fintype.card (Sets (Fin r) r) = 1 := by
    unfold Sets
    rw [← Nat.card_eq_fintype_card,powersetCard.card,Nat.card_eq_fintype_card,
      Fintype.card_fin,Nat.choose_self]
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp h
  exact (hx s).trans (hx _).symm

theorem minors_right (X : Matrix I (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ) :
    minors (X * R) = R.det • minors X := by
  rw [minors,compound_mul]
  ext s
  change (compound r X * compound r R) s (whole r) =
    R.det * compound r X s (whole r)
  rw [mul_apply,Finset.sum_eq_single (whole r)]
  · rw [full_minor,mul_comm]
  · exact fun i _ hi ↦ False.elim (hi (top_unique i))
  · simp

theorem recover_columns (X : Matrix I (Fin r) ℝ)
    (A B : Matrix I I ℝ) (h : B * A = 1) :
    (compound r B).toEuclideanLin (minors (A * X)) = minors X := by
  rw [← minors_mul,← Matrix.mul_assoc,h,Matrix.one_mul]

theorem rank_volume {X : Matrix I (Fin r) ℝ} (hx : Xᵀ * X = 1) :
    ‖minors X‖ = 1 := by
  have h := gram X
  rw [hx,det_one] at h
  nlinarith [norm_nonneg (minors X)]

theorem gram_strict {X : Matrix I (Fin r) ℝ} (hx : Xᵀ * X = 1)
    (A : Matrix I I ℝ) (ha : IsUnit A.det) :
    0 < det ((A * X)ᵀ * (A * X)) := by
  rw [← gram]
  have h : minors (A * X) ≠ 0 := by
    intro he
    have hi := recover_columns X A A⁻¹ (nonsing_inv_mul A ha)
    rw [he,map_zero] at hi
    have hm := rank_volume hx
    rw [← hi,norm_zero] at hm
    exact zero_ne_one hm
  exact pow_pos (norm_pos_iff.mpr h) _

end Top

end RowWalk
end
