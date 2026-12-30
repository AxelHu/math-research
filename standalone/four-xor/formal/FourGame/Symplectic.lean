module

public import FourGame.Table
public import Mathlib.GroupTheory.Exponent

@[expose] public section

/-!
# A primitive symplectic pair over an arbitrary finite abelian group

Take an element of order equal to the exponent. The character sending
it to the reciprocal of its order extends from the cyclic subgroup by
divisibility of the circle. Perfection gives the other basis element.
No decomposition theorem for finite abelian groups is needed.
-/

noncomputable section

namespace FourGame

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

structure Symplectic (A : Pairing G) : Prop where
  alternating : ∀ x, A x x = 0
  perfect : Function.Bijective A

theorem Symplectic.skew {A : Pairing G} (h : Symplectic A) (x y : G) :
    A x y = -A y x := by
  have hs := h.alternating (x+y)
  rw [map_add A, AddMonoidHom.add_apply, map_add, map_add, h.alternating x,
    h.alternating y, zero_add, add_zero] at hs
  exact eq_neg_of_add_eq_zero_left hs

namespace Cyclic

open AddSubgroup

def index (x : G) (a : zmultiples x) : ℤ :=
  Classical.choose (mem_zmultiples_iff.mp a.property)

theorem index_spec (x : G) (a : zmultiples x) : index x a • x = (a : G) :=
  Classical.choose_spec (mem_zmultiples_iff.mp a.property)

theorem transport {x : G} {y : H} (h : addOrderOf x = addOrderOf y)
    {m n : ℤ} (he : m • x = n • x) : m • y = n • y := by
  rw [zsmul_eq_zsmul_iff_modEq] at he ⊢
  rwa [h] at he

def send (x : G) (y : H) (h : addOrderOf x = addOrderOf y) : zmultiples x →+ H where
  toFun a := index x a • y
  map_zero' := by
    exact (transport h ((index_spec x 0).trans (zero_smul ℤ x).symm)).trans (zero_smul ℤ y)
  map_add' a b := by
    rw [← add_smul]
    apply transport h
    rw [index_spec, add_smul, index_spec, index_spec]
    rfl

theorem send_generator (x : G) (y : H) (h : addOrderOf x = addOrderOf y) :
    send x y h ⟨x, mem_zmultiples x⟩ = y :=
  (transport h ((index_spec x ⟨x, mem_zmultiples x⟩).trans (one_smul ℤ x).symm)).trans
    (one_smul ℤ y)

theorem extend (S : AddSubgroup G) (f : S →+ Angle) :
    ∃ χ : G →+ Angle, ∀ z : S, χ z = f z := by
  obtain ⟨r,hr⟩ := (Module.Baer.of_isDivisibleBy Angle).extension_property
    S.subtype.toIntLinearMap S.subtype_injective f.toIntLinearMap
  exact ⟨r.toAddMonoidHom, fun z => LinearMap.congr_fun hr z⟩

theorem character (x : G) (y : Angle) (h : addOrderOf x = addOrderOf y) :
    ∃ χ : G →+ Angle, χ x = y := by
  obtain ⟨χ,hχ⟩ := extend (zmultiples x) (send x y h)
  exact ⟨χ, (hχ ⟨x, mem_zmultiples x⟩).trans (send_generator x y h)⟩

def root (d : ℕ) : Angle := ↑((1 : ℝ) / d)

theorem root_order {d : ℕ} (hd : 0 < d) : addOrderOf (root d) = d :=
  AddCircle.addOrderOf_period_div hd

theorem mem_root {d : ℕ} (hd : 0 < d) {z : Angle} (hz : d • z = 0) :
    z ∈ zmultiples (root d) := by
  obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff hd).mp hz
  rw [AddCircle.natCast_div_mul_eq_nsmul] at hm
  exact mem_zmultiples_iff.mpr ⟨m, (natCast_zsmul _ _).trans hm⟩

theorem exponent_exists (G : Type*) [AddCommGroup G] [Finite G] :
    AddMonoid.ExponentExists G :=
  ⟨Nat.card G, Nat.card_pos, fun x =>
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)⟩

end Cyclic

open Cyclic

/-- Two generators whose pairing generates all possible pairing values. -/
structure Primitive (A : Pairing G) where
  e : G
  f : G
  nonzero : A e f ≠ 0
  order_e : addOrderOf (A e f) = addOrderOf e
  order_f : addOrderOf (A e f) = addOrderOf f
  spans : ∀ x y, A x y ∈ AddSubgroup.zmultiples (A e f)

theorem Symplectic.primitive [Finite G] [Nontrivial G] {A : Pairing G} (h : Symplectic A) :
    Nonempty (Primitive A) := by
  let d := AddMonoid.exponent G
  have hd : 0 < d := AddMonoid.exponent_pos.mpr (exponent_exists G)
  obtain ⟨f,hf⟩ := AddMonoid.exists_addOrderOf_eq_exponent (exponent_exists G)
  obtain ⟨χ,hχ⟩ := character f (root d) (hf.trans (root_order hd).symm)
  obtain ⟨e,he⟩ := h.perfect.2 χ
  have hroot : A e f = root d := by rw [he,hχ]
  have ho : addOrderOf (A e f) = d := by rw [hroot, root_order hd]
  have heq : addOrderOf (A e f) = addOrderOf e := by
    apply Nat.dvd_antisymm
    · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      rw [← AddMonoidHom.smul_apply, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
      rfl
    rw [ho]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (AddMonoid.exponent_nsmul_eq_zero e)
  have hn : A e f ≠ 0 := by
    intro hz
    rw [hz, addOrderOf_zero] at ho
    obtain ⟨x,hx⟩ := exists_ne (0 : G)
    have hdx : d • x = 0 := AddMonoid.exponent_nsmul_eq_zero _
    rw [← ho, one_smul] at hdx
    exact hx hdx
  refine ⟨⟨e,f,hn,heq,ho.trans hf.symm,fun x y => ?_⟩⟩
  rw [hroot]
  apply mem_root hd
  rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero]

end FourGame
