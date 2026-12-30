module
public import CommutingLifts.ChromaticTailSplitting
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# The Leibniz presentation of Kähler differentials with arbitrary base-linear targets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

open KaehlerDifferential TensorProduct

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

def Leibniz (F : A →ₗ[R] A →ₗ[R] M) : Prop :=
  ∀ a b c, F a (b*c) = F (a*b) c + F (a*c) b

abbrev mu (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A] :
    A ⊗[R] A →ₐ[R] A := Algebra.TensorProduct.lmul' R

namespace Leibniz

variable {F : A →ₗ[R] A →ₗ[R] M} (h : Leibniz F)

include h

lemma right_one (a : A) : F a 1 = 0 := by
  have he := h a 1 1
  rw [mul_one, mul_one] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

lemma rule (u v : A ⊗[R] A) :
    TensorProduct.lift F (u*v) = TensorProduct.lift F (mu R u • v) +
      TensorProduct.lift F (mu R v • u) := by
  refine TensorProduct.inductionOn u ?_ ?_
  · intro a b
    refine TensorProduct.inductionOn v ?_ ?_
    · intro c d
      rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.lift.tmul, h]
      simp only [mu, Algebra.TensorProduct.lmul'_apply_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, TensorProduct.lift.tmul]
      rw [show a*c*b = a*b*c by ring, show a*c*d = c*d*a by ring]
    · intro x y h₁ h₂
      rw [mul_add, map_add, h₁, h₂, map_add, smul_add, add_smul, map_add, map_add,
        add_add_add_comm]
  · intro x y h₁ h₂
    rw [add_mul, map_add, h₁, h₂, map_add, add_smul, smul_add, map_add, map_add,
      add_add_add_comm]

lemma kill_square {w : A ⊗[R] A} (hw : w ∈ (ideal R A)^2) :
    TensorProduct.lift F w = 0 := by
  rw [sq] at hw
  refine Submodule.mul_induction_on (C := fun t => TensorProduct.lift F t = 0) hw ?_ ?_
  · intro u hu v hv
    change mu R u = 0 at hu
    change mu R v = 0 at hv
    rw [h.rule, hu, hv, zero_smul, zero_smul, map_zero, add_zero]
  · intro u v hu hv
    rw [map_add, hu, hv, add_zero]

abbrev linearD (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    A ⊗[R] A →ₗ[R] Ω[A⁄R] := ((D R A).tensorProductTo).restrictScalars R

lemma factors :
    (linearD R A).ker ≤ (TensorProduct.lift F).ker := by
  intro u hu
  change (D R A).tensorProductTo u = 0 at hu
  let c : A ⊗[R] A := mu R u ⊗ₜ[R] (1 : A)
  have hc : (D R A).tensorProductTo c = 0 := by
    simp [c, Derivation.tensorProductTo_tmul]
  have hm : u - c ∈ ideal R A := by
    change mu R (u-c) = 0
    simp [c, mu]
  have hs : u - c ∈ (ideal R A)^2 := by
    rw [← (ideal R A).toCotangent_eq_zero ⟨_, hm⟩, ← D_tensorProductTo]
    exact (map_sub (D R A).tensorProductTo u c).trans (by rw [hu,hc,sub_self]; rfl)
  have ht := h.kill_square hs
  rw [map_sub, sub_eq_zero] at ht
  rw [LinearMap.mem_ker, ht]
  exact h.right_one _

omit h in
def descend (h : Leibniz F) : Ω[A⁄R] →ₗ[R] M :=
  (LinearMap.liftOfSurjective (f := linearD R A) (tensorProductTo_surjective R A))
    ⟨_, h.factors⟩

lemma descend_tensor (t : A ⊗[R] A) :
    h.descend ((D R A).tensorProductTo t) = TensorProduct.lift F t :=
  LinearMap.equivOfSurjective_apply (f := linearD R A) (tensorProductTo_surjective R A)
    h.factors

lemma descend_apply (a b : A) : h.descend (a • D R A b) = F a b := by
  rw [← Derivation.tensorProductTo_tmul, h.descend_tensor]
  rfl

end Leibniz

lemma omega_ext {u v : Ω[A⁄R] →ₗ[R] M}
    (h : ∀ a b : A, u (a • D R A b) = v (a • D R A b)) : u = v := by
  apply LinearMap.ext
  intro t
  obtain ⟨w, rfl⟩ := tensorProductTo_surjective R A t
  refine TensorProduct.inductionOn w ?_ ?_
  · intro a b
    exact h a b
  · intro x y hx hy
    rw [map_add, map_add, map_add, hx, hy]

end ChromaticTail

end
end CommutingLifts
