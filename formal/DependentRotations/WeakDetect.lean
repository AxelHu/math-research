import DependentRotations.WeakEigenBlock

/-!
# A nontrivial scalar block detecting a nonzero skew operator
-/

noncomputable section
namespace DependentRotations.Mixing
open Module TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : E →L[ℝ] E}

theorem SkewReal.detecting_block (hx : SkewReal X) (hn : X ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ℂ, z ≠ 0 ∧
      ∃ F : (E →L[ℝ] E) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ,
        F 1 = 1 ∧ F X = z • 1 ∧ ∀ U V, V*X=X*V → F (U*V) = F U * F V := by
  obtain ⟨z,hz,hμ⟩ := hx.complex_eigenvalue hn
  haveI : FiniteDimensional ℂ (ℂ ⊗[ℝ] E) := complexify_finite
  let W := (complexifyOperator X).eigenspace z
  haveI : Nontrivial W := W.nontrivial_iff_ne_bot.mpr (End.hasEigenvalue_iff.mp hμ)
  obtain ⟨W',hw⟩ := W.exists_isCompl
  let p := W.linearProjOfIsCompl W' hw
  let b := finBasis ℂ W
  have hp : ∀ x : W, p x.val = x := Submodule.linearProjOfIsCompl_apply_left hw
  refine ⟨finrank ℂ W,finrank_pos,z,hz,eigenBlock p b,eigenBlock_one p b hp,
    eigenBlock_scalar p b hp X z (fun x => End.mem_eigenspace_iff.mp x.property),?_⟩
  intro U V hv
  have he := congrArg complexifyOperator hv
  rw [complexify_mul,complexify_mul] at he
  exact eigenBlock_mul p b hp U V (preserves_eigenspace he z)

end DependentRotations.Mixing
