module
public import CommutingLifts.ChromaticTailKilling
public import CommutingLifts.ChromaticTailCyclic

/-!
# The two tensor factors and the truncation presentation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

open TensorProduct Polynomial

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (m : ℕ)

def rightVariable : Trunc R m →ₐ[R] Trunc S m :=
  AdjoinRoot.liftAlgHom (X^m) (Algebra.ofId R _) (Y S m) (by simp [Y_nil])

def tensorToTrunc : S ⊗[R] Trunc R m →ₐ[S] Trunc S m :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (rightVariable R S m)
    (fun _ _ => Commute.all _ _)

def truncToTensor : Trunc S m →ₐ[S] S ⊗[R] Trunc R m :=
  AdjoinRoot.liftAlgHom (X^m) (Algebra.ofId S _) (1 ⊗ₜ[R] Y R m)
    (by simp [Algebra.TensorProduct.tmul_pow, Y_nil])

lemma tensorToTrunc_y :
    tensorToTrunc R S m (1 ⊗ₜ[R] Y R m) = Y S m := by
  rw [tensorToTrunc, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

lemma truncToTensor_y :
    truncToTensor R S m (Y S m) = 1 ⊗ₜ[R] Y R m :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

def tensorTrunc : S ⊗[R] Trunc R m ≃ₐ[S] Trunc S m := by
  refine AlgEquiv.ofAlgHom (tensorToTrunc R S m) (truncToTensor R S m) ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change tensorToTrunc R S m (truncToTensor R S m (Y S m)) = Y S m
    rw [truncToTensor_y, tensorToTrunc_y]
  · apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply AdjoinRoot.algHom_ext
      change truncToTensor R S m (tensorToTrunc R S m (1 ⊗ₜ[R] Y R m)) = 1 ⊗ₜ[R] Y R m
      rw [tensorToTrunc_y, truncToTensor_y]

lemma fold_tensor :
    ((fold (Y_nil R m)).restrictScalars R).comp
      ((tensorTrunc R (Trunc R m) m).toAlgHom.restrictScalars R) =
        mu R (A := Trunc R m) := by
  apply Algebra.TensorProduct.ext
  · apply AdjoinRoot.algHom_ext
    change fold (Y_nil R m) (tensorTrunc R (Trunc R m) m (Y R m ⊗ₜ[R] 1)) =
      mu R (Y R m ⊗ₜ[R] (1 : Trunc R m))
    rw [show Y R m ⊗ₜ[R] (1 : Trunc R m) =
          algebraMap (Trunc R m) (Trunc R m ⊗[R] Trunc R m) (Y R m) from rfl,
        AlgEquiv.commutes, AlgHom.commutes]
    exact (mul_one (Y R m)).symm
  · apply AdjoinRoot.algHom_ext
    change fold (Y_nil R m) (tensorToTrunc R (Trunc R m) m (1 ⊗ₜ[R] Y R m)) =
      mu R ((1 : Trunc R m) ⊗ₜ[R] Y R m)
    rw [tensorToTrunc_y, mu, Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

lemma edge_mem_tensor (p : Trunc R m ⊗[R] Trunc R m) :
    tensorTrunc R (Trunc R m) m p ∈ edge (Y R m) m ↔
      p ∈ KaehlerDifferential.ideal R (Trunc R m) := by
  rw [edge_mem_iff (Y_nil R m)]
  change ((fold (Y_nil R m)).restrictScalars R).comp
      ((tensorTrunc R (Trunc R m) m).toAlgHom.restrictScalars R) p = 0 ↔ mu R p = 0
  rw [fold_tensor]

end ChromaticTail

end
end CommutingLifts
