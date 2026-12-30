module

public import FourGame
public import FourAnalysis.Corrected

@[expose] public section

/-!
# A symmetric self-duality for any finite abelian group

Take a character sending an element of maximum order to a primitive
root. This splits off the element's cyclic subgroup. The contribution
of this coordinate is (m,n) ↦ mn/d, with no division by two.
-/

noncomputable section

namespace FourLower

open FourGame FourGame.Cyclic Finset

variable {G : Type*} [AddCommGroup G]

theorem onto_dual [Finite G] (B : Pairing G)
    (hs : ∀ x y, B x y = B y x) (hi : Function.Injective B) :
    Function.Surjective B := by
  classical
  let := Fintype.ofFinite G
  intro χ
  by_contra! hn
  let f := fun x y => cis (B x y - χ y)
  have left (x) : (∑ y, f x y) = 0 :=
    sum_char_zero (B x - χ) (sub_ne_zero.mpr (hn x))
  have right (y) (hy : y ≠ 0) : (∑ x, f x y) = 0 := by
    have hz : B y ≠ 0 := by rw [← map_zero B, hi.ne_iff]; exact hy
    unfold f
    simp only [hs _ y, sub_eq_add_neg, cis_add, ← sum_mul]
    rw [sum_char_zero _ hz, zero_mul]
  have he := sum_comm (s := univ) (t := univ) (f := f)
  simp only [left, sum_const_zero] at he
  rw [sum_eq_single (0 : G) (fun y _ hy => right y hy) (by simp)] at he
  simp [f, cis_zero] at he
  exact (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') he.symm

structure Axis (G : Type*) [AddCommGroup G] where
  e : G
  χ : G →+ Angle
  nonzero : χ e ≠ 0
  same_order : addOrderOf (χ e) = addOrderOf e
  spans : ∀ x, χ x ∈ AddSubgroup.zmultiples (χ e)

theorem axis_exists [Finite G] [Nontrivial G] : Nonempty (Axis G) := by
  let d := AddMonoid.exponent G
  have hd : 0 < d := AddMonoid.exponent_pos.mpr (exponent_exists G)
  obtain ⟨e,he⟩ := AddMonoid.exists_addOrderOf_eq_exponent (exponent_exists G)
  obtain ⟨χ,hχ⟩ := character e (root d) (he.trans (root_order hd).symm)
  have ho : addOrderOf (χ e) = d := by rw [hχ,root_order hd]
  have hn : χ e ≠ 0 := by
    intro hz
    rw [hz,addOrderOf_zero] at ho
    obtain ⟨x,hx⟩ := exists_ne (0 : G)
    have hdx : d • x = 0 := AddMonoid.exponent_nsmul_eq_zero _
    rw [← ho,one_smul] at hdx
    exact hx hdx
  refine ⟨⟨e,χ,hn,ho.trans he.symm,fun x => ?_⟩⟩
  rw [hχ]
  apply mem_root hd
  rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero]

namespace Axis

variable (a : Axis G)

def n (x : G) := index (a.χ a.e) ⟨a.χ x,a.spans x⟩

theorem n_spec (x : G) : a.n x • a.χ a.e = a.χ x := index_spec _ ⟨_,a.spans x⟩

theorem axis_symmetric (x y : G) : a.n x • a.χ y = a.n y • a.χ x := by
  rw [← a.n_spec y, ← a.n_spec x, zsmul_comm]

def form : Pairing G :=
  AddMonoidHom.mk' (fun x => a.n x • a.χ) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply]
    rw [a.axis_symmetric (x+y), map_add, smul_add, a.axis_symmetric z x,
      a.axis_symmetric z y])

theorem form_e (x : G) : a.form x a.e = a.χ x := a.n_spec x

def rem : G →+ G := AddMonoidHom.id G -
  (send _ _ a.same_order).comp (a.χ.codRestrict _ a.spans)

theorem rem_apply (x : G) : a.rem x = x - a.n x • a.e := rfl

def project : G →+ a.χ.ker :=
  a.rem.codRestrict _ (by
    intro x
    rw [AddMonoidHom.mem_ker, rem_apply, map_sub, map_zsmul, n_spec, sub_self])

theorem project_e : a.project a.e = 0 := by
  apply Subtype.ext
  change a.e - send _ _ a.same_order ⟨a.χ a.e,a.spans a.e⟩ = 0
  rw [send_generator,sub_self]

theorem project_ker (x : a.χ.ker) : a.project x = x := by
  have hx : a.χ (x : G) = 0 := x.property
  have hz : (a.χ.codRestrict _ a.spans) x = 0 := Subtype.ext hx
  apply Subtype.ext
  change (x : G) - send _ _ a.same_order ((a.χ.codRestrict _ a.spans) x) = x
  rw [hz, map_zero, sub_zero]

theorem smaller [Finite G] : Nat.card a.χ.ker < Nat.card G := by
  rw [← AddSubgroup.card_top (G := G)]
  refine AddSubgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ?_)
  intro he
  exact a.nonzero (show a.e ∈ a.χ.ker from by rw [he]; trivial)

theorem combine {B : Pairing a.χ.ker} (hi : Function.Injective B) :
    Function.Injective (a.form + pull B a.project : Pairing G) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hxy (y : G) : a.form x y + B (a.project x) (a.project y) = 0 :=
    DFunLike.congr_fun hx y
  have he := hxy a.e
  rw [form_e, project_e, map_zero, add_zero] at he
  have hz : a.project x = 0 := by
    apply hi
    apply AddMonoidHom.ext
    intro y
    have hy := hxy y
    have hzero : a.form x y = 0 := by
      change a.n x • a.χ y = 0
      rw [a.axis_symmetric, he, smul_zero]
    rw [hzero, zero_add, project_ker] at hy
    rw [map_zero]
    exact hy
  have hh : (⟨x,he⟩ : a.χ.ker) = 0 := (a.project_ker ⟨x,he⟩).symm.trans hz
  exact congrArg Subtype.val hh

end Axis

theorem symmetric_duality (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ B : Pairing G, (∀ x y, B x y = B y x) ∧ Function.Bijective B := by
  suffices ∃ B : Pairing G, (∀ x y, B x y = B y x) ∧ Function.Injective B by
    obtain ⟨B,hs,hi⟩ := this
    exact ⟨B,hs,hi,onto_dual B hs hi⟩
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    rcases subsingleton_or_nontrivial G with hs|ht
    · exact ⟨0,fun _ _ => rfl,fun _ _ _ => Subsingleton.elim _ _⟩
    obtain ⟨a⟩ := axis_exists (G := G)
    obtain ⟨B,hb,hi⟩ := ih _ (a.smaller.trans_eq hn) a.χ.ker rfl
    exact ⟨a.form + pull B a.project,
      fun x y => congrArg₂ (· + ·) (a.axis_symmetric x y) (hb _ _),a.combine hi⟩

end FourLower
