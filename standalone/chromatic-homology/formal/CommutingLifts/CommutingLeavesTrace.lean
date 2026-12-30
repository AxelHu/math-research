module
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel

/-!
# The norm obstruction for a finite group and maps modulo trace
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

/-- A bundled representation. No freeness or semisimplicity is assumed. -/
structure Lattice (R G : Type) [CommRing R] [Group G] where
  V : Type
  [add : AddCommGroup V]
  [scalars : Module R V]
  ρ : Representation R G V

attribute [instance] Lattice.add Lattice.scalars

namespace Lattice

variable {R G : Type} [CommRing R] [Group G]
variable {A B C D E F : Lattice R G}

abbrev Lin (A B : Lattice R G) := A.V →ₗ[R] B.V

@[simp] lemma one_act (A : Lattice R G) (x : A.V) : A.ρ 1 x = x := by
  rw [map_one, one_apply_eq_self]

lemma mul_act (A : Lattice R G) (g h : G) (x : A.V) :
    A.ρ (g*h) x = A.ρ g (A.ρ h x) := by rw [map_mul, mul_apply_eq_comp]

@[simp] lemma undo (A : Lattice R G) (g : G) (x : A.V) :
    A.ρ g (A.ρ g⁻¹ x) = x := by rw [← mul_act, mul_inv_cancel, one_act]

@[simp] lemma cancel (A : Lattice R G) (g : G) (x : A.V) :
    A.ρ g⁻¹ (A.ρ g x) = x := by rw [← mul_act, inv_mul_cancel, one_act]

def Inter (f : Lin A B) : Prop := ∀ g x, f (A.ρ g x) = B.ρ g (f x)

lemma inter_id (A : Lattice R G) : Inter (A := A) (B := A) LinearMap.id :=
  fun _ _ => rfl

lemma Inter.comp {f : Lin B C} {h : Lin A B} (hf : Inter f) (hh : Inter h) :
    Inter (f.comp h) := by
  intro g x
  rw [LinearMap.comp_apply, hh, hf, LinearMap.comp_apply]

lemma Inter.sub {f h : Lin A B} (hf : Inter f) (hh : Inter h) :
    Inter (f-h) := by
  intro g x
  rw [LinearMap.sub_apply, hh, hf, LinearMap.sub_apply, map_sub]

variable [Fintype G]

def tr (f : Lin A B) : Lin A B :=
  ∑ g : G, (B.ρ g).comp (f.comp (A.ρ g⁻¹))

lemma tr_apply (f : Lin A B) (x : A.V) :
    tr f x = ∑ g : G, B.ρ g (f (A.ρ g⁻¹ x)) := by
  simp [tr, LinearMap.sum_apply]

lemma tr_inter (f : Lin A B) : Inter (tr f) := by
  intro h x
  rw [tr_apply, tr_apply, map_sum, ← Equiv.sum_comp (Equiv.mulLeft h)
    (fun g => B.ρ g (f (A.ρ g⁻¹ (A.ρ h x))))]
  refine sum_congr rfl fun g _ => ?_
  change B.ρ (h*g) (f (A.ρ (h*g)⁻¹ (A.ρ h x))) = _
  rw [mul_inv_rev, A.mul_act, cancel, B.mul_act]

lemma tr_pre (f : Lin B C) {h : Lin A B} (hh : Inter h) :
    tr (f.comp h) = (tr f).comp h := by
  ext x
  unfold Inter at hh
  simp [tr_apply, hh]

lemma tr_post {f : Lin B C} (hf : Inter f) (h : Lin A B) :
    tr (f.comp h) = f.comp (tr h) := by
  ext x
  unfold Inter at hf
  simp [tr_apply, hf, map_sum]

def Null (f : Lin A B) : Prop := ∃ t : Lin A B, tr t = f

def Weak (A : Lattice R G) : Prop :=
  Null (A := A) (B := A) LinearMap.id

lemma Null.pre {f : Lin B C} (hf : Null f) {h : Lin A B} (hh : Inter h) :
    Null (f.comp h) := by
  obtain ⟨t,rfl⟩ := hf
  exact ⟨_, tr_pre t hh⟩

lemma Null.post {h : Lin A B} (hh : Null h) {f : Lin B C} (hf : Inter f) :
    Null (f.comp h) := by
  obtain ⟨t,rfl⟩ := hh
  exact ⟨_, tr_post hf t⟩

lemma Null.is_inter {f : Lin A B} (hf : Null f) : Inter f := by
  obtain ⟨t,rfl⟩ := hf
  exact tr_inter _

lemma null_zero (A B : Lattice R G) : Null (0 : Lin A B) := by
  refine ⟨0, ?_⟩
  ext x
  simp [tr_apply]

lemma null_factor (hw : B.Weak) {f : Lin A B} {h : Lin B C}
    (hf : Inter f) (hh : Inter h) : Null (h.comp f) :=
  (Null.pre hw hf).post hh

lemma Null.neg {f : Lin A B} (hf : Null f) : Null (-f) := by
  obtain ⟨t,rfl⟩ := hf
  refine ⟨-t,?_⟩
  ext x
  simp [tr_apply]

lemma Null.sub {f h : Lin A B} (hf : Null f) (hh : Null h) : Null (f-h) := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hh
  refine ⟨a-b, ?_⟩
  ext x
  simp [tr_apply, sum_sub_distrib]

def Stable (A B : Lattice R G) : Prop :=
  ∃ (f : Lin A B) (h : Lin B A), Inter f ∧ Inter h ∧
    Null (h.comp f - LinearMap.id) ∧ Null (f.comp h - LinearMap.id)

lemma stable_refl (A : Lattice R G) : Stable A A := by
  refine ⟨LinearMap.id, LinearMap.id, inter_id A, inter_id A, ?_, ?_⟩ <;>
    rw [LinearMap.id_comp, sub_self] <;> exact null_zero _ _

end Lattice

end CommutingLeaves

end
end CommutingLifts
