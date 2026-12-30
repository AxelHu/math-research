module

public import FourGame.Split
public import FourGame.Monomial

@[expose] public section

/-!
# Weyl operators in square-root dimension

The basis label remembers only the first of the two isotropic
coordinates. A local question translates that coordinate, and its phase
pairs the whole question against the stored first coordinate.
-/

noncomputable section

namespace FourGame

variable {G D : Type*} [AddCommGroup G] [AddCommGroup D]
    {A B : Pairing G}

abbrev WeylBasis (G : Type*) := Fin (Nat.card G).sqrt

/-- A label map, a translation and a phase table. The two displayed laws
specify the action on every basis label, since labels are surjective. -/
structure Presentation (B : Pairing G) where
  label : G → WeylBasis G
  shift : G → Equiv.Perm (WeylBasis G)
  phase : G → WeylBasis G → Angle
  onto : Function.Surjective label
  translate : ∀ x y, shift x (label y) = label (x+y)
  evaluate : ∀ x y, phase x (label y) = B x y

namespace Presentation

variable (W : Presentation B)

def opposite : Presentation (-B) where
  label := W.label
  shift := W.shift
  phase x y := -W.phase x y
  onto := W.onto
  translate := W.translate
  evaluate x y := congrArg Neg.neg (W.evaluate x y)

def unitary (x : G) : Monomial (WeylBasis G) := ⟨W.shift x, W.phase x⟩

theorem act (x y : G) :
    (W.unitary x).op (ket (W.label y)) = cis (B x y) • ket (W.label (x+y)) := by
  rw [Monomial.op_ket]
  change cis (W.phase x (W.label y)) • ket (W.shift x (W.label y)) = _
  rw [W.evaluate, W.translate]

theorem multiplier (x y : G) (t : WeylBasis G) :
    (W.unitary x).op ((W.unitary y).op (ket t)) =
      cis (B x y) • (W.unitary (x+y)).op (ket t) := by
  obtain ⟨z,rfl⟩ := W.onto t
  rw [W.act, map_smul, W.act, W.act, smul_smul, smul_smul, ← cis_add,
    ← cis_add, map_add B, AddMonoidHom.add_apply, map_add, add_assoc x]
  rw [add_left_comm, add_comm (B y z)]

end Presentation

namespace Split

variable (S : Split A D)

theorem card_square (S : Split A D) : Nat.card G = Nat.card D * Nat.card D :=
  (Nat.card_congr S.pair.toEquiv).symm.trans (Nat.card_prod D D)

def first : G →+ D := (AddMonoidHom.fst D D).comp S.pair.symm.toAddMonoidHom

def embed : D →+ G := S.pair.toAddMonoidHom.comp (AddMonoidHom.inl D D)

def project : G →+ G := S.embed.comp S.first

theorem project_apply (x : G) : S.project x = S.pair ((S.pair.symm x).1,0) := rfl

theorem project_first (a : D) : S.first (S.embed a) = a :=
  congrArg Prod.fst (S.pair.symm_apply_apply (a,0))

theorem cross (x y : G) :
    A x y = A x (S.project y) + A (S.project x) y := by
  obtain ⟨⟨a,b⟩,rfl⟩ := S.pair.surjective x
  obtain ⟨⟨c,d⟩,rfl⟩ := S.pair.surjective y
  rw [project_apply, project_apply, S.pair.symm_apply_apply, S.pair.symm_apply_apply]
  have split (u v : D) : S.pair (u,v) = S.pair (u,0) + S.pair (0,v) := by
    rw [← map_add]; simp
  rw [split a b, split c d]
  simp only [map_add, AddMonoidHom.add_apply, S.left, S.right, add_zero, zero_add]

def form : Pairing G := (A.flip.comp S.project).flip

theorem form_apply (x y : G) : S.form x y = A x (S.project y) := rfl

theorem form_alt (h : Symplectic A) (x y : G) : alt S.form x y = A x y := by
  rw [alt, form_apply, form_apply, h.skew y, sub_neg_eq_add, ← S.cross]

def index [Finite G] : D ≃ WeylBasis G := by
  haveI : Finite D := Finite.of_injective S.embed
    (Function.LeftInverse.injective (g := S.first) S.project_first)
  exact Finite.equivFinOfCardEq (by rw [S.card_square, Nat.sqrt_eq])

def presentation [Finite G] : Presentation S.form where
  label x := S.index (S.first x)
  shift x := S.index.permCongr (Equiv.addLeft (S.first x))
  phase x t := A x (S.embed (S.index.symm t))
  onto t := ⟨S.embed (S.index.symm t), by simp only [S.project_first, S.index.apply_symm_apply]⟩
  translate x y := by rw [Equiv.permCongr_apply, S.index.symm_apply_apply, map_add]; rfl
  evaluate x y := by rw [S.index.symm_apply_apply]; rfl

end Split

theorem Symplectic.square [Finite G] (h : Symplectic A) :
    (Nat.card G).sqrt ^ 2 = Nat.card G := by
  obtain ⟨D,_,⟨S⟩⟩ := h.splitting
  rw [S.card_square, Nat.sqrt_eq, sq]

theorem Symplectic.polarize [Finite G] (h : Symplectic A) :
    ∃ B : Pairing G, (∀ x y, alt B x y = A x y) ∧ Nonempty (Presentation B) := by
  obtain ⟨D,_,⟨S⟩⟩ := h.splitting
  exact ⟨S.form, S.form_alt h, ⟨S.presentation⟩⟩

end FourGame
