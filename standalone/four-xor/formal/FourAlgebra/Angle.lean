module

public import FourAlgebra.Counted

@[expose] public section

/-!
# The circle-valued interface

This layer converts the common denominator into additive angles and allows
arbitrary circle-valued polarizations as inputs. The output endomorphisms
come with both the representing identities and the lower bound.
-/

namespace FourAlgebra

noncomputable section

abbrev AnglePair (G : Type*) [AddCommGroup G] := G →+ G →+ UnitAddCircle

variable {G : Type*} [AddCommGroup G] [Finite G]

theorem dual_bijective (A : AnglePair G) (ha : Function.Injective A) :
    Function.Bijective A := by
  let ψ : AddChar UnitAddCircle ℂ := Circle.coeHom.compAddChar AddCircle.toCircle_addChar
  have hi : Function.Injective ψ :=
    Subtype.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  obtain ⟨hf,hc⟩ := dual_size (G := G) ψ hi
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (G →+ UnitAddCircle)
  have eq := (Nat.card_le_card_of_injective A ha).antisymm hc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at eq
  exact (Fintype.bijective_iff_injective_and_card A).mpr ⟨ha, eq⟩

omit [Finite G] in
theorem represent_polarization (J P : AnglePair G)
    (hj : Function.Bijective J) (ha : ∀ x, J x x = 0)
    (hp : ∀ x y, P x y - P y x = J x y) :
    ∃ T : G →+ G, (∀ x y, P x y = J (T x) y) ∧
      ∀ x y, J (T x) y + J x (T y) = J x y := by
  let e := AddEquiv.ofBijective J hj
  let T := e.symm.toAddMonoidHom.comp P
  have he (x : G) : J (T x) = P x := e.apply_symm_apply (P x)
  have hs (x y : G) : J x y = -J y x := by
    have h := ha (x+y)
    rw [map_add J, AddMonoidHom.add_apply, map_add, map_add, ha, ha,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨T, fun x y => ?_, fun x y => ?_⟩
  · rw [he]
  · rw [hs x (T y), he, he, ← sub_eq_add_neg, hp]

variable {n k : ℕ} {H : Mat n} {M : Operator n}

def angle (H : Mat n) : AnglePair (Space n) :=
  AddMonoidHom.mk' (fun x => ZMod.toAddCircle.comp (form H x))
    (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change ZMod.toAddCircle (pairing H (x+y) z) =
        ZMod.toAddCircle (pairing H x z) + ZMod.toAddCircle (pairing H y z)
      rw [pairing_add_left, map_add])

theorem angle_apply (x y : Space n) :
    angle H x y = ZMod.toAddCircle (pairing H x y) := rfl

theorem GoodPair.angle_first (h : GoodPair H M k) : Function.Bijective (angle H) := by
  apply dual_bijective
  intro x y he
  apply h.first
  apply AddMonoidHom.ext
  intro z
  apply ZMod.toAddCircle_injective
  exact DFunLike.congr_fun he z

theorem GoodPair.angle_polarizations (h : GoodPair H M k)
    (P Q : AnglePair (Space n))
    (hp : ∀ x y, P x y - P y x = angle H x y)
    (hq : ∀ x y, Q x y - Q y x = angle H (M x) y) :
    ∃ T U : Operator n,
      (∀ x y, P x y = angle H (T x) y) ∧
      (∀ x y, Q x y = angle H (M (U x)) y) ∧
      2^k < Nat.card (Set.range (U-T)) := by
  have h₁ (x) : angle H x x = 0 := by rw [angle_apply, h.alternating, map_zero]
  have h₂ (x) : angle H (M x) x = 0 := by rw [angle_apply, h.second, map_zero]
  obtain ⟨T,he,hT⟩ := represent_polarization (angle H) P h.angle_first h₁ hp
  obtain ⟨U,hu,hU⟩ := represent_polarization ((angle H).comp M) Q
    (h.angle_first.comp h.unit) h₂ hq
  refine ⟨T,U,he,hu,h.separated T U ?_ ?_⟩
  · intro x y
    apply ZMod.toAddCircle_injective
    rw [map_add]
    exact hT x y
  · intro x y
    apply ZMod.toAddCircle_injective
    rw [map_add]
    exact hU x y

end

end FourAlgebra
