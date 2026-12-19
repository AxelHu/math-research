import PencilComponents.Equations

/-! The coordinate ring of the normalized equations is free of rank
eight. Both composites of the two explicit maps are identities. -/
noncomputable section
namespace PencilComponents.Cubic
open MvPolynomial

variable (K : Type*) [CommRing K]

theorem forward_backward : (forward K).comp (backward K) = AlgHom.id K (Model K) := by
  have h (i : Fin 4) :
      ((forward K).comp (backward K)) (gens K i) = AlgHom.id K (Model K) (gens K i) := by
    rw [AlgHom.comp_apply, on_gens, on_vars, AlgHom.id_apply]
  exact Relations.determined _ _ (h 0) (h 1) (h 2) (h 3)

theorem backward_forward : (backward K).comp (forward K) = AlgHom.id K (Quot K) := by
  apply Ideal.Quotient.algHom_ext K
  apply MvPolynomial.algHom_ext
  intro i
  change backward K (forward K (vars K i)) = vars K i
  rw [on_vars, on_gens]

def normalForm : Quot K ≃ₐ[K] Model K :=
  AlgEquiv.ofAlgHom (forward K) (backward K) (forward_backward K) (backward_forward K)

def normalCoordinates : Quot K ≃ₗ[K] (Fin 8 → K) :=
  (normalForm K).toLinearEquiv.trans (Model.coordinates K)

theorem length_eight (F : Type*) [Field F] :
    Module.finrank F (Quot F) = 8 := by
  rw [(normalForm F).toLinearEquiv.finrank_eq, Model.dimension]

end PencilComponents.Cubic
