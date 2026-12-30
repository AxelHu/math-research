module

public import PriceGrid.Local

/-!
# Complementary prefix and suffix constraints

Equality of the row characters on the prefix kernel is necessary and
sufficient for a prescribed value to extend a fixed strict suffix inside
a check fiber. This is the annihilator relation, in row coordinates.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (C : AddSubgroup ((j : J) → A j)) (w : J → ℝ)
variable [Fintype J] [∀ j, Fintype (A j)] (P : ∀ j, Port (A j))

/-- Every allowed next value extends. The argument uses the local
bijection, so no extension of characters is left as a hypothesis. -/
theorem suffix_iff (hw : Function.Injective w) (x : (i : J) → A i) (j : J) (a : A j) :
    (∃ y, syndrome C P y = syndrome C P x ∧
       (∀ i, w i < w j → y i = x i) ∧ y j = a) ↔
    ∀ k ∈ kernelAt C w j, (P j).row a k = (P j).row (x j) k := by
  constructor
  · rintro ⟨y,he,hs,rfl⟩
    exact suffix_pair C w P hw he j hs
  · intro ha
    let d := Function.update (fun i => digit C w i (x i)) j (digit C w j a)
    obtain ⟨y,hy⟩ := (router_bijective C w P hw).surjective (syndrome C P x, d)
    have he : syndrome C P y = syndrome C P x := congrArg Prod.fst hy
    have hd (i : J) : digit C w i (y i) = d i := congrFun (congrArg Prod.snd hy) i
    have hs : ∀ i, w i < w j → y i = x i := by
      refine lower_unique C w P hw he (fun i => w i < w j)
        (fun _ _ hij hli => hli.trans hij) ?_
      intro i hi
      rw [hd]
      exact Function.update_of_ne (fun h => hi.ne (congrArg w h)) _ _
    refine ⟨y,he,hs,?_⟩
    have hmem : y j - a ∈ kernelAt C w j :=
      (digit_eq_iff C w j _ _).mp ((hd j).trans (Function.update_self _ _ _))
    exact (P j).separates _ _
      ((suffix_pair C w P hw he j hs _ hmem).trans (ha _ hmem).symm)

/-- For every additive subgroup, specifying a coset and a character
of the subgroup gives exactly one letter of a port. -/
theorem coset_character {G : Type} [AddCommGroup G] [Fintype G]
    (p : Port G) (K : AddSubgroup G) :
    Function.Bijective (fun a : G =>
      ((QuotientAddGroup.mk a : G ⧸ K), (p.row a).compAddMonoidHom K.subtype)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    have he : (QuotientAddGroup.mk b : G ⧸ K) = QuotientAddGroup.mk a :=
      congrArg Prod.fst h.symm
    have hm : a - b ∈ K := by
      rw [sub_eq_neg_add]
      exact QuotientAddGroup.eq.mp he
    exact p.separates a b (congrArg (fun f : AddChar K ℂ => f ⟨a-b, hm⟩)
      (congrArg Prod.snd h))
  · rw [Fintype.card_prod, AddChar.card_eq]
    simpa only [Nat.card_eq_fintype_card] using K.card_eq_card_quotient_mul_card_addSubgroup

/-- Explicit orthogonal subgroup for the standard cyclic product pairing. -/
def perpendicular {p a : ℕ} [Fact p.Prime]
    (K : AddSubgroup (ZMod (p^a))) : AddSubgroup (ZMod (p^a)) where
  carrier := {x | ∀ k ∈ K, x * k = 0}
  zero_mem' := fun _ _ => zero_mul _
  add_mem' := by
    intro x y hx hy k hk
    rw [add_mul, hx k hk, hy k hk, add_zero]
  neg_mem' := by
    intro x hx k hk
    rw [neg_mul, hx k hk, neg_zero]

/-- Any coset and any reversed orthogonal coset meet once, also when
the kernel and its perpendicular coincide. -/
theorem cyclic_transversal {p a : ℕ} [Fact p.Prime]
    (K : AddSubgroup (ZMod (p^a))) (u v : ZMod (p^a)) :
    ∃! x : ZMod (p^a), x - u ∈ K ∧ rev x - v ∈ perpendicular K := by
  let k := (ZMod.stdAddChar.mulShift v).compAddMonoidHom K.subtype
  let f := fun x : ZMod (p^a) =>
    ((QuotientAddGroup.mk x : ZMod (p^a) ⧸ K),
      ((cyclicPort p a).row x).compAddMonoidHom K.subtype)
  have e (x : ZMod (p^a)) : f x = (QuotientAddGroup.mk u, k) ↔
      x - u ∈ K ∧ rev x - v ∈ perpendicular K := by
    unfold f
    rw [Prod.mk.injEq, eq_comm, QuotientAddGroup.eq, sub_eq_neg_add]
    apply and_congr_right
    intro _
    constructor
    · intro he z hz
      have he' : ZMod.stdAddChar (rev x * z) = ZMod.stdAddChar (v * z) :=
        congrArg (fun f : AddChar K ℂ => f ⟨z,hz⟩) he
      rw [sub_mul, ZMod.injective_stdAddChar he', sub_self]
    · intro he
      apply AddChar.ext
      intro z
      change ZMod.stdAddChar (rev x * z.val) = ZMod.stdAddChar (v * z.val)
      apply congrArg
      apply sub_eq_zero.mp
      rw [← sub_mul]
      exact he z.val z.property
  obtain ⟨x,hx,hu⟩ := (coset_character (cyclicPort p a) K).existsUnique
    (QuotientAddGroup.mk u, k)
  exact ⟨x,(e x).mp hx,fun y hy => hu y ((e y).mpr hy)⟩

end PhasePrices.Grid
