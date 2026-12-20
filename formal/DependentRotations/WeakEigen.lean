import DependentRotations.WeakTraceRank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A nonzero real skew operator has a nonzero complex eigenvalue

The proof uses the trace of the square and scalar extension. We do not
have to equip the scalar extension with an inner product.
-/

noncomputable section
namespace DependentRotations.Mixing
open Module TensorProduct

theorem eigenvalue_of_not_nilpotent {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (X : End ℂ V) (hx : ¬IsNilpotent X) :
    ∃ z : ℂ, z ≠ 0 ∧ X.HasEigenvalue z := by
  by_contra! h
  have he : X.maxGenEigenspace 0 = ⊤ := by
    apply top_unique
    rw [← X.iSup_maxGenEigenspace_eq_top]
    apply iSup_le
    intro z
    by_cases hz : z = 0
    · exact hz ▸ le_rfl
    · suffices X.maxGenEigenspace z = ⊥ from this.trans_le bot_le
      by_contra hn
      have hg : X.HasUnifEigenvalue z ⊤ := hn
      exact h z hz (hg.lt zero_lt_one)
  apply hx
  rw [LinearMap.isNilpotent_iff_charpoly,LinearMap.charpoly_eq_X_pow_iff]
  intro x
  have hmem : x ∈ X.maxGenEigenspace 0 := by rw [he]; trivial
  simpa only [End.mem_maxGenEigenspace,zero_smul,sub_zero] using hmem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def complexifyOperator : (E →L[ℝ] E) →ₗ[ℝ] End ℂ (ℂ ⊗[ℝ] E) :=
  (End.baseChangeHom ℝ ℂ E).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)

theorem complexify_one :
    complexifyOperator (1 : E →L[ℝ] E) = 1 :=
  map_one (End.baseChangeHom ℝ ℂ E)

theorem complexify_mul (X Y : E →L[ℝ] E) :
    complexifyOperator (X*Y) = complexifyOperator X * complexifyOperator Y :=
  map_mul (End.baseChangeHom ℝ ℂ E) X.toLinearMap Y.toLinearMap

theorem complexify_finite [FiniteDimensional ℝ E] : FiniteDimensional ℂ (ℂ ⊗[ℝ] E) :=
  Module.Finite.of_basis (Algebra.TensorProduct.basis ℂ (finBasis ℝ E))

theorem SkewReal.complex_eigenvalue [FiniteDimensional ℝ E] {X : E →L[ℝ] E}
    (hx : SkewReal X) (hn : X ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ (complexifyOperator X).HasEigenvalue z := by
  haveI : FiniteDimensional ℂ (ℂ ⊗[ℝ] E) := complexify_finite
  apply eigenvalue_of_not_nilpotent
  intro h
  have ht := isNilpotent_iff_eq_zero.mp
    (LinearMap.isNilpotent_trace_of_isNilpotent (h.pow_of_pos (by decide : 2 ≠ 0)))
  rw [sq,← complexify_mul] at ht
  change LinearMap.trace ℂ _ ((X*X).toLinearMap.baseChange ℂ) = 0 at ht
  rw [LinearMap.trace_baseChange] at ht
  apply hn
  apply hx.eq_zero_of_trace (a := 1) (by simp)
  rw [mul_one]
  exact Complex.ofReal_injective (ht.trans Complex.ofReal_zero.symm)

end DependentRotations.Mixing
