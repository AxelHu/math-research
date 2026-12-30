module
public import CommutingLifts.ChromaticTailLeibnizLift

/-!
# Identifying the second summand with maps from the Kähler module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

open KaehlerDifferential TensorProduct

variable {R B A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]
variable {P : Slots B R} {V : Conditions P M}

/-- Functions on the slots that respect the Lie relations and the Killing
relations. For honest bracket slots these are the invariant symmetric forms. -/
def killingValues (V : Conditions P M) : Submodule R (B → M) where
  carrier := {f | f ∈ V.allowed ∧ (∀ i, f (P.rev i) = f i) ∧
    ∀ ⦃i j k⦄, P.tri i j k → f i = f j}
  add_mem' := by
    rintro f g ⟨hf, hr, hi⟩ ⟨hg, hs, hj⟩
    exact ⟨V.allowed.add_mem hf hg,
      fun i => congrArg₂ (· + ·) (hr i) (hs i),
      fun _ _ _ h => congrArg₂ (· + ·) (hi h) (hj h)⟩
  zero_mem' := ⟨V.allowed.zero_mem, fun _ => rfl, fun _ _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hf, hr, hi⟩
    exact ⟨V.allowed.smul_mem c hf, fun i => congrArg (c • ·) (hr i),
      fun _ _ _ h => congrArg (c • ·) (hi h)⟩

namespace Forms

variable (D₀ : Forms V A)

lemma rule : Leibniz D₀.val := by
  intro a b c
  funext i
  exact D₀.leibniz a b c i

lemma mem_killing (a b : A) : D₀.val a b ∈ killingValues V :=
  ⟨D₀.mem a b, fun i => D₀.symm i _ _, fun _ _ _ h => D₀.invariant h _ _⟩

lemma mem_descend (u : Ω[A⁄R]) : D₀.rule.descend u ∈ killingValues V := by
  obtain ⟨w, rfl⟩ := tensorProductTo_surjective R A u
  rw [D₀.rule.descend_tensor]
  refine TensorProduct.inductionOn w ?_ ?_
  · intro a b
    exact D₀.mem_killing a b
  · intro s t hs ht
    rw [map_add]
    exact (killingValues V).add_mem hs ht

def toOmega : Ω[A⁄R] →ₗ[R] killingValues V :=
  D₀.rule.descend.codRestrict (killingValues V) D₀.mem_descend

lemma toOmega_val (a b : A) :
    (D₀.toOmega (a • D R A b)).val = D₀.val a b := D₀.rule.descend_apply a b

def ofOmega (f : Ω[A⁄R] →ₗ[R] killingValues V) : Forms V A where
  val := (TensorProduct.mk R A A).compr₂
    ((killingValues V).subtype.comp (f.comp (Leibniz.linearD R A)))
  mem a b := (f (a • D R A b)).property.1
  symm i a b := (f (a • D R A b)).property.2.1 i
  invariant h a b := (f (a • D R A b)).property.2.2 h
  leibniz a b c i := by
    change (f (a • D R A (b*c))).val i =
      (f ((a*b) • D R A c)).val i + (f ((a*c) • D R A b)).val i
    rw [Derivation.leibniz, smul_add, mul_smul, mul_smul, map_add]
    rfl

lemma ofOmega_val (f : Ω[A⁄R] →ₗ[R] killingValues V) (a b : A) :
    (ofOmega f).val a b = (f (a • D R A b)).val := rfl

def omegaEquiv (V : Conditions P M) (A : Type*) [CommRing A] [Algebra R A] :
    Forms V A ≃ (Ω[A⁄R] →ₗ[R] killingValues V) where
  toFun := toOmega
  invFun := ofOmega
  left_inv F := by
    apply Forms.ext
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    rw [ofOmega_val, toOmega_val]
  right_inv f := by
    apply omega_ext
    intro a b
    apply Subtype.ext
    rw [toOmega_val, ofOmega_val]

end Forms

def currentEquiv (V : Conditions P M) (A : Type*) [CommRing A] [Algebra R A] :
    Current V A ≃ Plain V A × (Ω[A⁄R] →ₗ[R] killingValues V) :=
  (splitJacobi V A).trans ((Equiv.refl _).prodCongr (Forms.omegaEquiv V A))

end ChromaticTail

end
end CommutingLifts
