module

public import FourGame.Plane

@[expose] public section

/-!
# Symplectic splitting without a classification hypothesis

Induction on the order of the group yields a product of two isomorphic
isotropic subgroups. This is exactly what the smaller local representation
requires.
-/

noncomputable section

namespace FourGame

universe u

variable {G : Type u} [AddCommGroup G] {A : Pairing G}
    {D : Type*} [AddCommGroup D]

structure Split (A : Pairing G) (D : Type*) [AddCommGroup D] where
  pair : (D × D) ≃+ G
  left : ∀ x y : D, A (pair (x,0)) (pair (y,0)) = 0
  right : ∀ x y : D, A (pair (0,x)) (pair (0,y)) = 0

namespace Primitive

variable (p : Primitive A) (S : Split (pull A p.perp.subtype) D)

def assemble : ((p.Axis × D) × (p.Axis × D)) →+ G where
  toFun x := p.E x.1.1 + p.F x.2.1 + (S.pair (x.1.2,x.2.2) : G)
  map_zero' := by
    change p.E 0 + p.F 0 + (S.pair 0 : G) = 0
    simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk,
      AddSubgroup.coe_add]
    abel

theorem assemble_apply (a b : p.Axis) (x y : D) :
    p.assemble S ((a,x),(b,y)) = p.E a + p.F b + (S.pair (x,y) : G) := rfl

theorem assemble_bijective (h : Symplectic A) : Function.Bijective (p.assemble S) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨⟨a,x⟩,⟨b,y⟩⟩ hz
    rw [assemble_apply] at hz
    obtain ⟨hu,hv⟩ := (p.mem_perp _).mp (S.pair (x,y)).property
    have ha := congrArg p.u hz
    have hb := congrArg p.v hz
    rw [map_add, map_add, u_E, p.u_F h, hu, map_zero, add_zero, add_zero] at ha
    rw [map_add, map_add, p.v_E h, v_F, hv, map_zero, zero_add, add_zero] at hb
    subst a b
    rw [map_zero, map_zero, add_zero, zero_add] at hz
    have hxy := S.pair.map_eq_zero_iff.mp (Subtype.ext hz : S.pair (x,y) = 0)
    have hx : x = 0 := congrArg Prod.fst hxy
    have hy : y = 0 := congrArg Prod.snd hxy
    subst x y
    rfl
  intro z
  obtain ⟨⟨x,y⟩,hxy⟩ := S.pair.surjective (p.project h z)
  refine ⟨((p.u z,x),(p.v z,y)), ?_⟩
  rw [assemble_apply, hxy]
  change _ + p.rem z = z
  rw [rem_apply]
  abel

def combine (h : Symplectic A) : Split A (p.Axis × D) where
  pair := AddEquiv.ofBijective _ (p.assemble_bijective S h)
  left := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    change A (p.assemble S ((a,x),(0,0))) (p.assemble S ((b,y),(0,0))) = 0
    rw [assemble_apply, assemble_apply, map_zero, add_zero, add_zero,
      map_add A, AddMonoidHom.add_apply, map_add, map_add,
      p.E_perp, h.skew (S.pair (x,0)) (p.E b), p.E_perp, neg_zero]
    have hxy : A (S.pair (x,0)) (S.pair (y,0)) = 0 := S.left x y
    rw [hxy, apply_E, apply_E, map_zsmul A, AddMonoidHom.smul_apply, map_zsmul,
      h.alternating, smul_zero, smul_zero, add_zero, add_zero]
  right := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    change A (p.assemble S ((0,0),(a,x))) (p.assemble S ((0,0),(b,y))) = 0
    rw [assemble_apply, assemble_apply, map_zero, zero_add, zero_add,
      map_add A, AddMonoidHom.add_apply, map_add, map_add,
      p.F_perp h, h.skew (S.pair (0,x)) (p.F b), p.F_perp h, neg_zero]
    have hxy : A (S.pair (0,x)) (S.pair (0,y)) = 0 := S.right x y
    rw [hxy, apply_F, apply_F, map_zsmul A, AddMonoidHom.smul_apply, map_zsmul,
      h.alternating, smul_zero, smul_zero, add_zero, add_zero]

end Primitive

theorem Symplectic.splitting [Finite G] (h : Symplectic A) :
    ∃ (D : Type u) (_ : AddCommGroup D), Nonempty (Split A D) := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    rcases subsingleton_or_nontrivial G with hs|ht
    · let e : (G × G) ≃+ G :=
        AddEquiv.ofBijective (AddMonoidHom.fst G G)
          ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨(x,0), rfl⟩⟩
      have hz (x y : G) : A x y = 0 := by rw [Subsingleton.elim y x, h.alternating]
      exact ⟨G, inferInstance, ⟨⟨e,fun _ _ => hz _ _,fun _ _ => hz _ _⟩⟩⟩
    obtain ⟨p⟩ := h.primitive
    have hlt := p.perp_smaller.trans_eq hn
    obtain ⟨D,addD,⟨S⟩⟩ := ih _ hlt (p.perp_symplectic h) rfl
    exact ⟨p.Axis × D, inferInstance, ⟨p.combine S h⟩⟩

end FourGame
