module

public import FourAnalysis.Separation
public import FourCircle

@[expose] public section

/-!
# Additive-circle interface

The second derivative of a genuine quadratic phase is a symmetric
biadditive pairing. Refinements with the multiplier convention
q(x) + q(y) = q(x+y) + B(x,y) give its negative.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

def phase (a : UnitAddCircle) : ℂ := a.toCircle

lemma phase_injective : Function.Injective phase :=
  (Circle.coe_injective).comp (AddCircle.injective_toCircle one_ne_zero)

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_add (a b : UnitAddCircle) : phase (a + b) = phase a * phase b := by
  rw [phase, AddCircle.toCircle_add, Circle.coe_mul]
  rfl

lemma phase_neg (a : UnitAddCircle) : phase (-a) = conj (phase a) := by
  rw [phase, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

lemma phase_sub (a b : UnitAddCircle) : phase (a - b) = phase a * conj (phase b) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

lemma phase_norm (a : UnitAddCircle) : ‖phase a‖ = 1 := Circle.norm_coe _

lemma phase_eq_one (a : UnitAddCircle) : phase a = 1 ↔ a = 0 := by
  rw [← phase_zero, phase_injective.eq_iff]

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W]
  {A B R S : X →+ W} {q : X → ℂ}

def polarValue (hq : Quadratic q) (a b : X) : UnitAddCircle :=
  FourCircle.angle ⟨diff b (diff a q) 0,
    mem_sphere_zero_iff_norm.2 (unit_diff (unit_diff hq.1 a) b 0)⟩

lemma phase_polarValue (hq : Quadratic q) (a b : X) :
    phase (polarValue hq a b) = diff b (diff a q) 0 := by
  let z : Circle := ⟨diff b (diff a q) 0,
    mem_sphere_zero_iff_norm.2 (unit_diff (unit_diff hq.1 a) b 0)⟩
  exact congrArg (fun w : Circle => (w : ℂ)) (FourCircle.exp_angle z)

lemma polarValue_add (hq : Quadratic q) (a b c : X) :
    polarValue hq a (b+c) = polarValue hq a b + polarValue hq a c := by
  apply phase_injective
  rw [phase_add, phase_polarValue, phase_polarValue, phase_polarValue, second_add hq]

lemma polarValue_symm (hq : Quadratic q) (a b : X) :
    polarValue hq a b = polarValue hq b a := by
  apply phase_injective
  rw [phase_polarValue, phase_polarValue, second_comm]

/-- Additive polarization in the same convention as the multiplicative derivative. -/
def polar (hq : Quadratic q) : X →+ X →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' _ (polarValue_add hq a)) (by
    intro a b
    ext1 x
    change polarValue hq (a+b) x = polarValue hq a x + polarValue hq b x
    rw [polarValue_symm, polarValue_add, polarValue_symm hq x a, polarValue_symm hq x b])

lemma polar_symm (hq : Quadratic q) (a b : X) : polar hq a b = polar hq b a :=
  polarValue_symm hq a b

lemma phase_polar (hq : Quadratic q) (a b : X) :
    phase (polar hq a b) = diff b (diff a q) 0 := phase_polarValue hq a b

lemma phase_polar_at (hq : Quadratic q) (a b x : X) :
    phase (polar hq a b) = diff b (diff a q) x := by
  rw [phase_polar, second_constant hq a b x]

lemma polar_twist (hq : Quadratic q) {p t : W → ℂ} (hp : Quadratic p) (ht : Quadratic t)
    (x y : X) :
    polar (quadratic_twist A B hq hp ht) x y =
      polar hq x y + (polar hp (A x) (A y) + polar ht (B x) (B y)) := by
  apply phase_injective
  simp only [phase_add, phase_polar]
  change diff y (diff x (fun z => q z * ((p ∘ A) z * (t ∘ B) z))) 0 = _
  simp only [diff_mul, diff_comp]
  simp only [Function.comp_apply, map_zero]

lemma phase_mixed (h : Coordinates R S) (hq : Quadratic q) (k t : W) :
    phase (polar hq (h.lift t) (h.symm.lift k)) = mixed h q k t := by
  rw [polar_symm, phase_polar, mixed]

section Refinement

variable {D : X →+ X →+ UnitAddCircle} {u : X → UnitAddCircle}

lemma refinement_diff (hu : ∀ x y, u x + u y = u (x + y) + D x y) (a z : X) :
    diff a (phase ∘ u) z = phase (u a - D z a) := by
  rw [diff, Function.comp_apply, Function.comp_apply, ← phase_sub]
  congr 1
  rw [eq_sub_of_add_eq (hu z a).symm]
  abel

lemma refinement_second (hu : ∀ x y, u x + u y = u (x + y) + D x y) (a b z : X) :
    diff b (diff a (phase ∘ u)) z = phase (-D b a) := by
  rw [diff, refinement_diff hu, refinement_diff hu, ← phase_sub,
    map_add, AddMonoidHom.add_apply]
  congr 1
  abel

theorem refinement_quadratic (hu : ∀ x y, u x + u y = u (x + y) + D x y) :
    Quadratic (phase ∘ u) := by
  refine ⟨fun z => phase_norm _, ?_⟩
  intro a b c z
  rw [diff, refinement_second hu, refinement_second hu, unit_mul_conj (phase_norm _)]

lemma refinement_polar (hu : ∀ x y, u x + u y = u (x + y) + D x y) (a b : X) :
    polar (refinement_quadratic hu) a b = -D a b := by
  apply phase_injective
  rw [polar_symm, phase_polar, refinement_second hu]

end Refinement
end
end FourAnalysis
