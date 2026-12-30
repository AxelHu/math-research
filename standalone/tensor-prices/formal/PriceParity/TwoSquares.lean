module
public import PriceParity.Binary
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Two squares in a finite commutative ring of odd order

Pass to the product of residue fields, then correct the error by
taking a square root of a unit congruent to one modulo the nilradical.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

open Polynomial

theorem field_two_squares {F : Type*} [Field F] [Finite F] (x : F) :
    ∃ a b : F, a ^ 2 + b ^ 2 = x := by
  classical
  let _ := Fintype.ofFinite F
  by_cases h : ringChar F = 2
  · obtain ⟨v,hv⟩ := FiniteField.isSquare_of_char_two h x
    exact ⟨v,0,by rw [sq,zero_pow (by decide : 2 ≠ 0),add_zero,hv]⟩
  simpa [sub_eq_zero,← add_sub_assoc] using
    FiniteField.exists_root_sum_quadratic (degree_X_pow 2) (degree_X_pow_sub_C two_pos x)
      (FiniteField.odd_card_of_char_ne_two h)

variable {R : Type*} [CommRing R] [Finite R]

theorem reduced_squares (x : R) : ∃ a b : R, a ^ 2 + b ^ 2 - x ∈ nilradical R := by
  classical
  let e := IsArtinianRing.quotNilradicalEquivPi R
  let π := Ideal.Quotient.mk (nilradical R)
  have hh (i : MaximalSpectrum R) :
      ∃ a b : R ⧸ i.asIdeal, a ^ 2 + b ^ 2 = e (π x) i := by
    let _ := IsArtinianRing.fieldOfSubtypeIsMaximal R i
    have : Finite (R ⧸ i.asIdeal) :=
      Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    exact field_two_squares _
  choose u v hv using hh
  obtain ⟨a,ha⟩ := (Ideal.Quotient.mk_surjective (I := nilradical R)) (e.symm u)
  obtain ⟨b,hb⟩ := (Ideal.Quotient.mk_surjective (I := nilradical R)) (e.symm v)
  refine ⟨a,b,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,map_add,map_pow,map_pow,ha,hb,sub_eq_zero]
  apply e.injective
  rw [map_add,map_pow,map_pow,e.apply_symm_apply,e.apply_symm_apply]
  exact funext hv

omit [Finite R] in
lemma unit_perturb {x y : R} (hx : IsUnit x) (hy : y-x ∈ nilradical R) : IsUnit y := by
  have hh := mem_nilradical.mp ((nilradical R).mul_mem_left (↑hx.unit⁻¹) hy)
  have ht := hx.mul hh.isUnit_one_add
  rwa [mul_add,mul_one,← mul_assoc,hx.mul_val_inv,one_mul,add_sub_cancel] at ht

theorem unipotent_root (h₂ : IsUnit (2:R)) {x : R} (hx : x - 1 ∈ nilradical R) :
    ∃ y : R, y - 1 ∈ nilradical R ∧ y ^ 2 = x := by
  let A := {y : R // y-1 ∈ nilradical R}
  let f : A → A := fun y => ⟨y.val ^ 2,by
    rw [show y.val^2-1=(y.val+1)*(y.val-1) by ring]
    exact (nilradical R).mul_mem_left _ y.property⟩
  have hinj : Function.Injective f := by
    intro u v h
    have hv : IsUnit (u.val+v.val) := unit_perturb h₂ (by
      rw [show u.val + v.val - 2 = (u.val-1)+(v.val-1) by ring]
      exact (nilradical R).add_mem u.property v.property)
    have he : u.val^2=v.val^2 := congrArg Subtype.val h
    apply Subtype.ext
    apply hv.mul_left_inj.mp
    rw [mul_add,mul_add,← sq,← sq,he,mul_comm v.val u.val,add_comm]
  obtain ⟨y,hy⟩ := Finite.injective_iff_surjective.mp hinj ⟨x,hx⟩
  exact ⟨y.val,y.property,congrArg Subtype.val hy⟩

theorem ring_two_squares (h₂ : IsUnit (2:R)) {x : R} (hx : IsUnit x) :
    ∃ a b : R, a ^ 2 + b ^ 2 = x := by
  obtain ⟨a,b,h⟩ := reduced_squares x
  let t := (a^2+b^2) * (↑hx.unit⁻¹ : R)
  have ht : t - 1 ∈ nilradical R := by
    have hh := (nilradical R).mul_mem_right (↑hx.unit⁻¹) h
    rwa [sub_mul,hx.mul_val_inv] at hh
  obtain ⟨y,hy,he⟩ := unipotent_root h₂ ht
  have hu := unit_perturb isUnit_one hy
  refine ⟨a * ↑hu.unit⁻¹,b * ↑hu.unit⁻¹,?_⟩
  apply (hu.pow 2).mul_left_inj.mp
  rw [mul_pow,mul_pow,← add_mul,mul_assoc,← mul_pow,hu.val_inv_mul,one_pow,mul_one,he]
  unfold t
  rw [mul_comm x, mul_assoc,hx.val_inv_mul,mul_one]


end
end PhasePrices.Parity
