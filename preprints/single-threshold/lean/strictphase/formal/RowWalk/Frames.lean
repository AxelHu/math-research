import RowWalk.Compound

/-! # Moving orthonormal frames and the true Jacobian -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Polar

open scoped MatrixOrder
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}

def root (X : Matrix I (Fin r) ℝ) := CFC.sqrt (Xᵀ * X)

omit [LinearOrder I] in
lemma gram_psd (X : Matrix I (Fin r) ℝ) : (Xᵀ * X).PosSemidef := by
  rw [← star_eq]
  exact posSemidef_conjTranspose_mul_self _

omit [LinearOrder I] in
lemma root_psd (X : Matrix I (Fin r) ℝ) : (root X).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

omit [LinearOrder I] in
lemma root_symm (X : Matrix I (Fin r) ℝ) : (root X)ᵀ = root X := by
  rw [← star_eq]
  exact (root_psd X).isHermitian.eq

omit [LinearOrder I] in
lemma square_root (X : Matrix I (Fin r) ℝ) : root X * root X = Xᵀ * X := by
  rw [← sq]
  exact CFC.sq_sqrt _ (gram_psd X).nonneg

theorem det_root (X : Matrix I (Fin r) ℝ) : (root X).det = ‖minors X‖ := by
  have he := congrArg Matrix.det (square_root X)
  rw [det_mul,← sq,← gram] at he
  exact (sq_eq_sq₀ (root_psd X).det_nonneg (norm_nonneg _)).mp he

omit [LinearOrder I] in
theorem orth_root (X : Matrix I (Fin r) ℝ) (h : IsUnit (root X).det) :
    (X * (root X)⁻¹)ᵀ * (X * (root X)⁻¹) = 1 := by
  rw [transpose_mul,transpose_nonsing_inv,root_symm,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,
    ← square_root,Matrix.mul_assoc (root X),Matrix.mul_nonsing_inv _ h,Matrix.mul_one,
    Matrix.nonsing_inv_mul _ h]

namespace Frame
variable (X : Frame I r) (A : (Matrix I I ℝ)ˣ)

def raw := A.valᵀ * X.mat

def stretch := root (X.raw A)

theorem det_positive : 0 < (X.stretch A).det := by
  rw [stretch,det_root]
  have h := gram_strict X.orth A.valᵀ (by
    rw [det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit)
  rw [← gram] at h
  exact (norm_nonneg _).lt_of_ne fun e ↦
    (ne_of_gt h) (by rw [← show 0 = ‖minors (A.valᵀ * X.mat)‖ from e,zero_pow (by decide)])

theorem stretch_unit : IsUnit (X.stretch A).det := isUnit_iff_ne_zero.mpr (X.det_positive A).ne'

def evolve : Frame I r :=
  ⟨X.raw A * (X.stretch A)⁻¹,orth_root (X.raw A) (X.stretch_unit A)⟩

theorem recover : (X.evolve A).mat * X.stretch A = X.raw A := by
  change X.raw A * (X.stretch A)⁻¹ * X.stretch A = _
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (X.stretch_unit A),Matrix.mul_one]

theorem rows : X.matᵀ * A.val = X.stretch A * (X.evolve A).matᵀ := by
  have h := congrArg Matrix.transpose (X.recover A)
  rw [transpose_mul,show (X.stretch A)ᵀ = X.stretch A from root_symm _,raw,
    transpose_mul,transpose_transpose] at h
  exact h.symm

theorem action : (compound r A.valᵀ).toEuclideanLin (minors X.mat) =
    (X.stretch A).det • minors (X.evolve A).mat := by
  rw [← minors_mul,← minors_right,X.recover]
  rfl

end Frame

end Polar

section Rows

variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}

abbrev InvertibleMatrix (I : Type*) [Fintype I] [DecidableEq I] := (Matrix I I ℝ)ˣ
abbrev Exterior (I : Type*) (r : ℕ) := Space (Sets I r)

def pull (r : ℕ) (A : InvertibleMatrix I) : Module.End ℝ (Exterior I r) :=
  (compound r A.valᵀ).toEuclideanLin

theorem pull_mul (r : ℕ) (A B : InvertibleMatrix I) :
    pull r (A * B) = (pull r B).comp (pull r A) := by
  rw [pull,Units.val_mul,transpose_mul,compound_mul,realize_mul]
  rfl

theorem pull_one (r : ℕ) :
    pull r (1 : InvertibleMatrix I) = LinearMap.id := by
  rw [pull,Units.val_one,transpose_one,compound_one,realize_one]

theorem undo (r : ℕ) (A : InvertibleMatrix I) (x : Exterior I r) :
    pull r A⁻¹ (pull r A x) = x := by
  rw [← LinearMap.comp_apply,← pull_mul,mul_inv_cancel,pull_one]
  rfl

theorem pull_injective (r : ℕ) (A : InvertibleMatrix I) : Function.Injective (pull r A) :=
  Function.LeftInverse.injective (undo r A)

namespace Frame
variable (X : Frame I r) (A : InvertibleMatrix I)

def blade := minors X.mat

theorem unit : ‖X.blade‖ = 1 := rank_volume X.orth

theorem read_step (x : Space I) :
    X.read (A.val.toEuclideanLin x) =
      (X.stretch A).toEuclideanLin ((X.evolve A).read x) := by
  unfold read
  rw [← LinearMap.comp_apply,← LinearMap.comp_apply,← realize_mul,← realize_mul,X.rows]

def jacobian :=
  √(X.matᵀ * A.val * A.valᵀ * X.mat).det

theorem jacobian_eq :
    X.jacobian A = ‖pull r A X.blade‖ := by
  rw [jacobian,pull,blade,← minors_mul,← Real.sqrt_sq (norm_nonneg (minors (A.valᵀ * X.mat))),
    gram,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

theorem stretch_eq : X.jacobian A = (X.stretch A).det := by
  rw [X.jacobian_eq,pull,blade,← minors_mul,stretch,det_root]
  rfl

theorem jacobian_pos : 0 < X.jacobian A := (X.stretch_eq A).symm ▸ X.det_positive A

theorem advance : pull r A X.blade = X.jacobian A • (X.evolve A).blade := by
  rw [X.stretch_eq]
  exact X.action A

theorem split (B : InvertibleMatrix I) :
    X.jacobian (A*B) = X.jacobian A * (X.evolve A).jacobian B := by
  rw [jacobian_eq,pull_mul,LinearMap.comp_apply,X.advance,map_smul,norm_smul,
    Real.norm_of_nonneg (X.jacobian_pos A).le,← jacobian_eq]

end Frame

end Rows

end RowWalk
end
