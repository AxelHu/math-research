module

public import PriceRectangle.Laws
public import PriceParity.Realize

/-! Passage to an additive comparison on phase states. An invertible
pair of transfer maps suffices, with no characteristic restriction.
The last result takes the structural matching input explicitly. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Rectangle

open PhasePrices.Parity Module

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
  {U X Y Z : Type u} [AddCommGroup U] [Module K U]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] {L : J → I → K}

variable {f : Phase I X} {g : Phase I Y}

theorem record_iff_transfer :
    RecordEq L f g ↔ ∃ (P : X ≃ₗ[K] Y) (D : Y ≃ₗ[K] X) (b : I → Y),
      Transfer L f (translate g b) P.toLinearMap D.toLinearMap := by
  rw [record_iff_independent]
  constructor
  · rintro ⟨P,Q,b,h⟩
    refine ⟨P,Q.symm,b,⟨?_⟩⟩
    intro W _ _ x y
    rw [h,post_inverse]
  · rintro ⟨P,D,b,h⟩
    refine ⟨P,D.symm,b,?_⟩
    intro W _ _ x y
    rw [h.act,post_inverse]

section States

variable {K : Type u} [Field K] {L : J → I → K}
  {a b : Code K I} {x y : States L} {m : ℕ}

theorem record_of_admissible {X Y Z : Type u} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    {f : Phase I X} {g : Phase I Y} {h : Phase I Z}
    (ha : Admissible L f g h) : RecordEq L f g := by
  obtain ⟨Q,b,A,_,_,_,_,he,_⟩ := ha
  exact record_iff_bilateral.mpr ⟨Q,b,A,he⟩

theorem record_of_pairing (h : SamePairing L a b) : RecordEq L a.phase b.phase := by
  obtain ⟨P,D,e⟩ := h
  refine record_iff_transfer.mpr ⟨P,D,0,?_⟩
  rwa [show translate b.phase 0 = b.phase by ext; simp [translate]]

theorem record_of_match (h : MatchAt x a b) : RecordEq L a.phase b.phase := by
  obtain ⟨c,d,e,t,_,he,hp,hd⟩ := h
  exact record_iff_transfer.mpr ⟨LinearEquiv.ofBijective _ hp,LinearEquiv.ofBijective _ hd,
    (fun i => (t i).2),blocks_main e he⟩

/-- The comparison descends along the existing affine phase quotient. -/
def Related (x y : States L) : Prop :=
  Quotient.liftOn₂ x y (fun a b => RecordEq L a.phase b.phase) (by
    intro a b c d hac hbd
    have s : RecordEq L a.phase c.phase := record_of_affine hac
    have t : RecordEq L b.phase d.phase := record_of_affine hbd
    exact propext ⟨fun h => s.symm.trans (h.trans t),fun h => s.trans (h.trans t.symm)⟩)

def comparison (L : J → I → K) : AddCon (States L) where
  r := Related
  iseqv := by
    constructor
    · intro w
      induction w using state_induction with
      | h a => exact RecordEq.refl L a.phase
    · intro w v
      refine Quotient.inductionOn₂ w v ?_
      intro a b
      exact fun (h : RecordEq L a.phase b.phase) => h.symm
    · intro w v z
      refine Quotient.inductionOn₃ w v z ?_
      intro a b c
      exact fun (h : RecordEq L a.phase b.phase) (k : RecordEq L b.phase c.phase) => h.trans k
  add' := by
    intro w x y z
    refine Quotient.inductionOn₂ w x ?_
    intro a b
    refine Quotient.inductionOn₂ y z ?_
    intro c d
    exact fun (h : RecordEq L a.phase b.phase) (k : RecordEq L c.phase d.phase) => h.join k

def label (L : J → I → K) : States L →+ (comparison L).Quotient :=
  (comparison L).mk'

theorem label_eq (L : J → I → K) (a b : Code K I) :
    label L (code L a) = label L (code L b) ↔ RecordEq L a.phase b.phase :=
  (comparison L).eq

/-- Erase the copy index on the matched list by comparing fibers of
the actual record classes. The target monoid need not be cancellative. -/
theorem label_of_power_match {p : Presentation x} {q : Presentation y}
    (hm : 0 < m) (h : PowerMatch m p q) : label L x = label L y := by
  have hq : label L (code L p.quad) = label L (code L q.quad) :=
    (label_eq _ _ _).mpr (record_of_pairing h.quadratic)
  obtain ⟨e,he⟩ := remove_copies hm (fun i => label L (code L (p.part i)))
    (fun i => label L (code L (q.part i))) h.copies
    (fun i => (label_eq _ _ _).mpr (record_of_match (h.matched i)))
  conv_lhs => rw [p.total,map_add,map_sum,hq]
  conv_rhs => rw [q.total,map_add,map_sum,← Equiv.sum_comp e]
  simp only [he]

theorem label_of_power (hw : Matching L) (hm : 0 < m) (h : m • x = m • y) :
    label L x = label L y := by
  obtain ⟨p,q,⟨hr⟩⟩ := hw m hm x y h
  exact label_of_power_match hm hr

theorem record_of_power (hw : Matching L) (hm : 0 < m)
    (h : m • code L a = m • code L b) : RecordEq L a.phase b.phase :=
  (label_eq L a b).mp (label_of_power hw hm h)

end States

end PhasePrices.Rectangle
