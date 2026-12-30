module
public import CommutingLifts.ChromaticTailChangeBase

/-!
# Kähler differentials of an integral truncation and the primitive cocycle decomposition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

open TensorProduct

variable {S T U : Type*} [CommRing S] [CommRing T] [CommRing U] [Algebra S T] [Algebra S U]

def cotangentCongr (I : Ideal T) (J : Ideal U) (e : T ≃ₐ[S] U)
    (he : ∀ x, e x ∈ J ↔ x ∈ I) : I.Cotangent ≃ₗ[S] J.Cotangent := by
  have hi : I ≤ J.comap e.toAlgHom := fun z hz => (he z).mpr hz
  have hj : J ≤ I.comap e.symm.toAlgHom := by
    intro z hz
    exact (he (e.symm z)).mp (by rw [e.apply_symm_apply]; exact hz)
  refine LinearEquiv.ofLinearMap (I.mapCotangent J e.toAlgHom hi)
    (J.mapCotangent I e.symm.toAlgHom hj) ?_ ?_
  · apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := J.toCotangent_surjective y
    rw [LinearMap.comp_apply, Ideal.mapCotangent_toCotangent,
      Ideal.mapCotangent_toCotangent, LinearMap.id_apply]
    exact congrArg J.toCotangent (Subtype.ext (e.apply_symm_apply z.val))
  · apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := I.toCotangent_surjective y
    rw [LinearMap.comp_apply, Ideal.mapCotangent_toCotangent,
      Ideal.mapCotangent_toCotangent, LinearMap.id_apply]
    exact congrArg I.toCotangent (Subtype.ext (e.symm_apply_apply z.val))

def omegaEdge (R : Type*) [CommRing R] (m : ℕ) :
    Ω[Trunc R m⁄R] ≃ₗ[Trunc R m] (edge (Y R m) m).Cotangent :=
  cotangentCongr (KaehlerDifferential.ideal R (Trunc R m)) _
    (tensorTrunc R (Trunc R m) m) (edge_mem_tensor R m)

def omegaRing (R : Type*) [CommRing R] (m : ℕ) :
    Ω[Trunc R m⁄R] ≃ₗ[Trunc R m] (Trunc R m ⧸ Ideal.span {m * (Y R m)^(m-1)}) :=
  (omegaEdge R m).trans (terminalEquiv (Y_nil R m)).symm

def omegaGroup (n : ℕ) :
    Ω[Trunc ℤ (n+1)⁄ℤ] ≃+ ((Fin n → ℤ) × ZMod (n+1)) :=
  (omegaEdge ℤ (n+1)).toAddEquiv.trans (terminalGroup n)

variable {B M : Type*} [AddCommGroup M] {P : Slots B ℤ}

/-- For arbitrary abelian targets, the extra part of the current cocycle
data consists of n ordinary Killing forms and a form killed by n+1. -/
def integralCurrent (V : Conditions P M) (n : ℕ) :
    Current V (Trunc ℤ (n+1)) ≃
      Plain V (Trunc ℤ (n+1)) × (((Fin n → ℤ) × ZMod (n+1)) →ₗ[ℤ] killingValues V) :=
  (currentEquiv V (Trunc ℤ (n+1))).trans ((Equiv.refl _).prodCongr
    (((omegaGroup n).toIntLinearEquiv.arrowCongr (LinearEquiv.refl ℤ _)).toEquiv))

end ChromaticTail

end
end CommutingLifts
