module

public import FourReverse.Support

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle}

open Equiv

namespace Model

variable (R : Model L s X)

lemma core_v {x : X} (hx : R.core x) (z : Y) (i : I) : R.core (R.row z i x) :=
  R.core_factor (R.row_apart z z) (fun j => R.at_site j _)
    (fun _ _ h _ hj => h.2 _ hj _) _ (R.eval_row z) hx i

lemma core_v_inv {x : X} (hx : R.core x) (z : Y) (i : I) : R.core ((R.row z i)⁻¹ x) := by
  have hv := R.row_apart z z
  exact R.core_factor (f := (R.row z)⁻¹) hv.inv_right.inv_left
    (fun j => (R.at_site j _).inv) (fun _ _ h _ hj => (h.2 _ hj _).inv_right)
    _ ((congrArg (fun p : Perm X => p R.state) (joint_inv hv)).trans (R.eval_inv z)) hx i

/-- Any pair of questions can be asked simultaneously. -/
def full (L : I → Y →+ G) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, ∃ x, L i x = a ∧ L j x = b

lemma realizes (h : full L) (i : I) (a : G) : ∃ z, L i z = a := by
  have ho : ∀ i : I, ∃ j, i ≠ j := by decide
  obtain ⟨j,hj⟩ := ho i
  obtain ⟨z,hz,_⟩ := h i j hj a 0
  exact ⟨z,hz⟩

lemma core_stable (h : full L) (i : I) (a : G) (x : X) :
    R.core (R.V i a x) ↔ R.core x := by
  obtain ⟨z,rfl⟩ := realizes h i a
  refine ⟨fun hx => ?_, fun hx => R.core_v hx z i⟩
  have hy := R.core_v_inv hx z i
  change R.core ((R.V i (L i z))⁻¹ (R.V i (L i z) x)) at hy
  rw [← Perm.mul_apply, inv_mul_cancel] at hy
  exact hy

lemma scalar_stable (a : Angle) (x : X) :
    R.core (R.scalar a x) ↔ R.core x := by
  refine ⟨fun hx => ?_, fun hx => R.core_scalar hx a⟩
  have hy := R.core_scalar hx (-a)
  rw [← Perm.mul_apply, ← R.add, neg_add_cancel, R.zero] at hy
  exact hy

lemma multiplier_stable (h : full L) (i : I) (a b : G) (x : X) :
    R.core (R.multiplier i a b x) ↔ R.core x := by
  have h₀ := R.core_stable h i (a+b) ((R.V i (a+b))⁻¹ x)
  rw [← Perm.mul_apply, mul_inv_cancel] at h₀
  simp only [multiplier, defect, Perm.mul_apply, R.core_stable h]
  exact h₀.symm

abbrev Core := {x : X // R.core x}

def phase (t : Angle) : Perm R.Core := (R.scalar t).subtypePerm (R.scalar_stable t)

def localDefect (h : full L) (i : I) (x y : G) : Perm R.Core :=
  (R.multiplier i x y).subtypePerm (R.multiplier_stable h i x y)

lemma phase_injective : Function.Injective R.phase := by
  intro a b he
  apply R.faithful
  exact congrArg Subtype.val (DFunLike.congr_fun he ⟨R.state,R.core_state⟩)

lemma phase_add (a b : Angle) : R.phase (a+b) = R.phase a * R.phase b := by
  apply Perm.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (R.add a b) x.val

end Model

end FourReverse
