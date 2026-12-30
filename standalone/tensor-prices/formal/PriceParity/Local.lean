module
public import PricePolar.Pullback
public import Mathlib.Algebra.Group.Idempotent

@[expose] public section

/-!
# Local phases and substitutions

A configuration is an I-tuple of alphabet symbols. Each of the J
readouts applies the given scalar coefficients. All identities of
phases below are equalities in a quotient by actual readout functions.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

abbrev Phase (I X : Type*) := (I → X) → UnitAddCircle

def read (L : J → I → K) (j : J) : (I → X) →ₗ[K] X where
  toFun x := ∑ i, L j i • x i
  map_add' x y := by simp [smul_add, sum_add_distrib]
  map_smul' a x := by simp [smul_comm _ a, smul_sum]

def localPhases (L : J → I → K) (U : Type u) [AddCommGroup U] [Module K U] :
    AddSubgroup (Phase I U) where
  carrier := {f | Polar.Local (fun i => (read (X := U) L i).toAddMonoidHom) f}
  zero_mem' := Polar.Local.const (0 : UnitAddCircle)
  add_mem' := fun h k => Polar.Local.add h k
  neg_mem' := by
    intro f hf
    have h := (Polar.Local.const (L := fun j =>
      (read (X := U) L j).toAddMonoidHom) (0 : UnitAddCircle)).sub hf
    exact ⟨h.choose,fun x => by simpa using h.choose_spec x⟩

abbrev Values (L : J → I → K) (U : Type u) [AddCommGroup U] [Module K U] :=
  Phase I U ⧸ localPhases L U

/-- A substitution that can be executed separately at every readout. -/
def routeSpace (L : J → I → K) (U X : Type u)
    [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X] :
    Submodule K ((I → U) → I → X) where
  carrier := {u | ∀ j, ∃ a : U → X, ∀ w, read L j (u w) = a (read L j w)}
  zero_mem' j := ⟨fun _ => 0,fun w => map_zero _⟩
  add_mem' := by
    intro u v hu hv j
    obtain ⟨a,ha⟩ := hu j
    obtain ⟨b,hb⟩ := hv j
    exact ⟨a+b,fun w => by rw [Pi.add_apply,map_add,ha,hb]; rfl⟩
  smul_mem' := by
    intro c u hu j
    obtain ⟨a,ha⟩ := hu j
    exact ⟨c • a,fun w => by rw [Pi.smul_apply,map_smul,ha]; rfl⟩

abbrev Route (L : J → I → K) (U X : Type u)
    [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X] :=
  ↥(routeSpace L U X)

def identity (L : J → I → K) : Route L X X :=
  ⟨id,fun _ => ⟨id,fun _ => rfl⟩⟩

def fixed (L : J → I → K) (t : I → X) : Route L U X :=
  ⟨fun _ => t,fun j => ⟨fun _ => read L j t,fun _ => rfl⟩⟩

omit [Fintype J] [Nonempty J] in
lemma read_linear (L : J → I → K) (j : J) (T : X →ₗ[K] Y) (x : I → X) :
    read L j (fun i => T (x i)) = T (read L j x) := by
  simp [read]

def post (T : X →ₗ[K] Y) : Route L U X →ₗ[K] Route L U Y where
  toFun x := ⟨fun w i => T (x.val w i),by
    intro j
    obtain ⟨a,ha⟩ := x.property j
    exact ⟨T ∘ a,fun w => by rw [read_linear,ha]; rfl⟩⟩
  map_add' x y := Subtype.ext (funext fun w => funext fun i => map_add T (x.val w i) (y.val w i))
  map_smul' a x := Subtype.ext (funext fun w => funext fun i => map_smul T a (x.val w i))

def cls (L : J → I → K) : Phase I U →+ Values L U :=
  QuotientAddGroup.mk' (localPhases L U)

def val (f : Phase I X) (x : Route L U X) : Values L U := cls L (f ∘ x.val)

lemma val_zero (f : Phase I X) : val f (0 : Route L U X) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (Polar.Local.const (f 0))

lemma val_const (x : Route L U X) (c : UnitAddCircle) : val (fun _ => c) x = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (Polar.Local.const c)

lemma val_sub (f g : Phase I X) (x : Route L U X) :
    val (f - g) x = val f x - val g x := map_sub (cls L) (f ∘ x.val) (g ∘ x.val)

lemma val_add (f g : Phase I X) (x : Route L U X) :
    val (f + g) x = val f x + val g x := map_add (cls L) (f ∘ x.val) (g ∘ x.val)

lemma val_id (L : J → I → K) (f : Phase I X) : val f (identity L) = cls L f := rfl

lemma pull_zero {f : Phase I X} (h : cls L f = 0) (x : Route L U X) : val f x = 0 := by
  obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  choose b hb using x.property
  refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨fun j => a j ∘ b j,fun w => ?_⟩
  change f (x.val w) = ∑ j, a j (b j (read L j w))
  simpa only [LinearMap.toAddMonoidHom_coe,hb] using ha (x.val w)

lemma pull {f g : Phase I X} (h : cls L f = cls L g) (x : Route L U X) : val f x = val g x := by
  have hz : cls L (f-g) = 0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp ((val_sub f g x).symm.trans (pull_zero hz x))

end
end PhasePrices.Parity
