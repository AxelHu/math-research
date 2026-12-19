import PeakFlat.UnitaryScalarExpansion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Complexifying a genuine real orthogonal motion preserves the matrix
inverse and intertwines every actual iterate on real input. -/
noncomputable section
namespace PeakFlat.RealUnitaryComplexification
open Matrix Finset PeakFlat.UnitaryScalarExpansion
open scoped ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]

def includeReal (x : EuclideanSpace ℝ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i=>((x i):ℂ))

theorem matrix_includeReal (M : Matrix I I ℝ) (x : EuclideanSpace ℝ I) :
    (M.map Complex.ofReal).toEuclideanLin (includeReal x) = includeReal (M.toEuclideanLin x) := by
  ext i
  change ∑ j,((M i j:ℝ):ℂ)*((x j:ℝ):ℂ) = ((∑ j,M i j*x j:ℝ):ℂ)
  push_cast
  rfl

def realMatrix (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) : Matrix I I ℝ :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℝ) U.toLinearMap

theorem realMatrix_toEuclidean (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    (realMatrix U).toEuclideanLin=U.toLinearMap := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℝ)).symm_apply_apply U.toLinearMap

theorem realMatrix_inverse (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    star (realMatrix U)=realMatrix U.symm := by
  let f := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℝ)
  change star (f U.toLinearMap)=f U.symm.toLinearMap
  have H : f (star U.toLinearMap)=star (f U.toLinearMap) := f.map_star' U.toLinearMap
  rw [←H]
  congr 1
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun U.adjoint_eq_symm x

theorem realMatrix_unitary (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    realMatrix U∈unitary (Matrix I I ℝ) := by
  apply Unitary.mem_iff.mpr
  rw [realMatrix_inverse]
  let f := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℝ)
  change f U.symm.toLinearMap*f U.toLinearMap=1 ∧ f U.toLinearMap*f U.symm.toLinearMap=1
  rw [←map_mul,←map_mul,←map_one f]
  constructor <;> congr 1
  · apply LinearMap.ext
    intro x
    exact U.symm_apply_apply x
  · apply LinearMap.ext
    intro x
    exact U.apply_symm_apply x

def complexMatrixHom : Matrix I I ℝ →⋆* Matrix I I ℂ where
  toMonoidHom := (Complex.ofRealHom.mapMatrix : Matrix I I ℝ →+* Matrix I I ℂ).toMonoidHom
  map_star' M := by
    change M.conjTranspose.map Complex.ofReal=(M.map Complex.ofReal).conjTranspose
    ext i j
    simp

def complexMatrixUnitary (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    unitary (Matrix I I ℂ) :=
  Unitary.map complexMatrixHom ⟨realMatrix U,realMatrix_unitary U⟩

def mapEuclideanCLM (M : Matrix I I ℂ) : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  M.toEuclideanLin.toContinuousLinearMap

theorem mapEuclideanCLM_unitary (M : unitary (Matrix I I ℂ)) :
    mapEuclideanCLM (M : Matrix I I ℂ) ∈ unitary (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) := by
  let f := LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun I ℂ)
  have hL : (M : Matrix I I ℂ).toEuclideanLin=f.symm M := rfl
  let L := (M : Matrix I I ℂ).toEuclideanLin
  have hL' : L=f.symm M := hL
  have h := (Unitary.mem_iff.mp M.property)
  have hML : f L=(M : Matrix I I ℂ) := hL'.symm ▸ f.apply_symm_apply M
  have hSt : f (star L)=star (f L) := f.map_star' L
  have hF : star L*L=1 ∧ L*star L=1 := by
    constructor
    · apply f.injective
      calc
        f (star L*L) = f (star L)*f L := f.map_mul _ _
        _ = star (M : Matrix I I ℂ)*(M : Matrix I I ℂ) := by rw [hSt,hML]
        _ = 1 := h.1
        _ = f 1 := f.map_one.symm
    · apply f.injective
      calc
        f (L*star L) = f L*f (star L) := f.map_mul _ _
        _ = (M : Matrix I I ℂ)*star (M : Matrix I I ℂ) := by rw [hSt,hML]
        _ = 1 := h.2
        _ = f 1 := f.map_one.symm
  apply Unitary.mem_iff.mpr
  constructor
  · apply ContinuousLinearMap.coe_injective
    exact hF.1
  · apply ContinuousLinearMap.coe_injective
    exact hF.2

def complexifiedUnitary (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) :
    EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I :=
  Unitary.linearIsometryEquiv ⟨mapEuclideanCLM (complexMatrixUnitary U),
    mapEuclideanCLM_unitary (complexMatrixUnitary U)⟩

theorem complexifiedUnitary_includeReal (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) :
    complexifiedUnitary U (includeReal x)=includeReal (U x) := by
  change ((realMatrix U).map Complex.ofReal).toEuclideanLin (includeReal x)=_
  rw [matrix_includeReal,realMatrix_toEuclidean]
  rfl

theorem complexifiedUnitary_iterate (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) (n : ℕ) :
    (((complexifiedUnitary U : EuclideanSpace ℂ I→EuclideanSpace ℂ I)^[n]) (includeReal x)) =
      includeReal (((U : EuclideanSpace ℝ I→EuclideanSpace ℝ I)^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,complexifiedUnitary_includeReal]

#print axioms complexifiedUnitary_iterate
end PeakFlat.RealUnitaryComplexification
