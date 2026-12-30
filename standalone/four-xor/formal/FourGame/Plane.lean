module

public import FourGame.Symplectic

@[expose] public section

/-!
# Splitting off a hyperbolic plane

The coefficients of a vector are read off by pairing with the two
chosen generators. The kernel of this pair of coefficients is the
orthogonal complement. Its restricted pairing is again perfect.
-/

noncomputable section

namespace FourGame.Primitive

open AddSubgroup Cyclic

variable {G : Type*} [AddCommGroup G] {A : Pairing G} (p : Primitive A)

abbrev Axis := ↥(zmultiples (A p.e p.f))

def E : p.Axis →+ G := send _ _ p.order_e

def F : p.Axis →+ G := send _ _ p.order_f

def u : G →+ p.Axis := (A.flip p.f).codRestrict _ (fun x => p.spans x p.f)

def v : G →+ p.Axis := (A p.e).codRestrict _ (fun x => p.spans p.e x)

theorem apply_E (a : p.Axis) : p.E a = index (A p.e p.f) a • p.e := rfl

theorem apply_F (a : p.Axis) : p.F a = index (A p.e p.f) a • p.f := rfl

theorem u_E (a : p.Axis) : p.u (p.E a) = a := by
  apply Subtype.ext
  change A (p.E a) p.f = (a : Angle)
  rw [apply_E, map_zsmul, AddMonoidHom.smul_apply, index_spec]

theorem v_F (a : p.Axis) : p.v (p.F a) = a := by
  apply Subtype.ext
  change A p.e (p.F a) = (a : Angle)
  rw [apply_F, map_zsmul, index_spec]

theorem v_E (h : Symplectic A) (a : p.Axis) : p.v (p.E a) = 0 := by
  apply Subtype.ext
  change A p.e (p.E a) = 0
  rw [apply_E, map_zsmul, h.alternating, smul_zero]

theorem u_F (h : Symplectic A) (a : p.Axis) : p.u (p.F a) = 0 := by
  apply Subtype.ext
  change A (p.F a) p.f = 0
  rw [apply_F, map_zsmul, AddMonoidHom.smul_apply, h.alternating, smul_zero]

def perp : AddSubgroup G := (p.u.prod p.v).ker

theorem mem_perp (x : G) : x ∈ p.perp ↔ p.u x = 0 ∧ p.v x = 0 := by
  rw [perp, AddMonoidHom.mem_ker, AddMonoidHom.prod_apply, Prod.mk_eq_zero]

theorem perp_smaller [Finite G] : Nat.card p.perp < Nat.card G := by
  rw [← AddSubgroup.card_top (G := G)]
  refine AddSubgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ?_)
  intro he
  have hm : p.e ∈ p.perp := by rw [he]; trivial
  exact p.nonzero (congrArg Subtype.val ((p.mem_perp _).mp hm).1)

def rem : G →+ G := AddMonoidHom.id G - p.E.comp p.u - p.F.comp p.v

theorem rem_apply (x : G) : p.rem x = x - p.E (p.u x) - p.F (p.v x) := rfl

theorem rem_mem (h : Symplectic A) (x : G) : p.rem x ∈ p.perp := by
  rw [mem_perp, rem_apply]
  simp only [map_sub, u_E, v_F, p.u_F h, p.v_E h, sub_zero, sub_self, and_self]

def project (h : Symplectic A) : G →+ p.perp := p.rem.codRestrict _ (p.rem_mem h)

theorem project_perp (h : Symplectic A) (x : p.perp) : p.project h x = x := by
  obtain ⟨hu,hv⟩ := (p.mem_perp x).mp x.property
  apply Subtype.ext
  change p.rem x = _
  rw [rem_apply, hu, hv, map_zero, map_zero, sub_zero, sub_zero]

theorem E_perp (a : p.Axis) (x : p.perp) : A (p.E a) x = 0 := by
  have hz : A p.e x = 0 := congrArg Subtype.val ((p.mem_perp x).mp x.property).2
  rw [apply_E, map_zsmul, AddMonoidHom.smul_apply, hz, smul_zero]

theorem F_perp (h : Symplectic A) (a : p.Axis) (x : p.perp) : A (p.F a) x = 0 := by
  have hz : A x p.f = 0 := congrArg Subtype.val ((p.mem_perp x).mp x.property).1
  rw [apply_F, map_zsmul, AddMonoidHom.smul_apply, h.skew p.f, hz, neg_zero, smul_zero]

theorem rem_perp (h : Symplectic A) (z : G) (x : p.perp) : A (p.rem z) x = A z x := by
  rw [rem_apply, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
    p.E_perp, p.F_perp h, sub_zero, sub_zero]

theorem perp_symplectic (h : Symplectic A) : Symplectic (pull A p.perp.subtype) := by
  refine ⟨fun x => h.alternating x, ?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    apply h.perfect.1
    apply AddMonoidHom.ext
    intro z
    rw [h.skew _ z, h.skew _ z, ← p.rem_perp h z x, ← p.rem_perp h z y,
      h.skew (p.rem z) x, h.skew (p.rem z) y]
    exact congrArg Neg.neg (congrArg Neg.neg (DFunLike.congr_fun he (p.project h z)))
  intro χ
  obtain ⟨z,hz⟩ := h.perfect.2 (χ.comp (p.project h))
  refine ⟨p.project h z, ?_⟩
  apply AddMonoidHom.ext
  intro x
  change A (p.rem z) x = χ x
  rw [p.rem_perp h z x, hz, AddMonoidHom.comp_apply, p.project_perp]

end FourGame.Primitive
