module

public import FourReverse.Recover
public import FourClasses.Minimum

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame


open FourClasses

variable {G X : Type*} [AddCommGroup G] {D : Diagonal G} {s : G × G → Angle}

def signed (B : I → Pairing G) : I → Pairing G := ![B 0, B 1, -B 2, -B 3]

lemma signed_total (D : Diagonal G) (B : I → Pairing G) :
    (D.table (signed B)).total = Model.sumPairs D.questions B := by
  have hm : (D.table (signed B)).mult = B := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact neg_neg (B 2)
    · exact neg_neg (B 3)
  unfold Table.total
  rw [hm]
  rfl

lemma can_ask [Finite G] (D : Diagonal G) : Model.full D.questions := by
  intro i j hij a b
  obtain ⟨x,hx⟩ := (D.independent hij).2 (a,b)
  exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩

def relabel (D : Diagonal G) : I → G ≃+ G :=
  ![AddEquiv.refl _, D.M, D.U, D.U.trans D.M]

lemma polar_relabel {A : Pairing G} {B : I → Pairing G} (hp : Polarizes D A B)
    (i : I) (x y : G) : alt (B i) x y = A (relabel D i x) y := by
  rw [hp, forms_value hp.admissible]
  fin_cases i <;> rfl

lemma alt_signed {B : I → Pairing G} {i : I} {x u y : G}
    (he : alt (B i) x y = alt (B i) u y) :
    alt (signed B i) x y = alt (signed B i) u y := by
  fin_cases i
  · exact he
  · exact he
  · simpa [signed, alt, sub_eq_add_neg, add_comm] using congrArg Neg.neg he
  · simpa [signed, alt, sub_eq_add_neg, add_comm] using congrArg Neg.neg he

/-- Recover the pairing, retaining all equalities of commutator
actions on the original vector. -/
theorem normalized_selected [Finite G] (R : Model D.questions s X) :
    ∃ A, Represents D A s ∧
      ∀ i x u, R.linked i x u → A (relabel D i x) = A (relabel D i u) := by
  obtain ⟨B,f,he,hl⟩ := R.recover_with_links (can_ask D)
  rw [← signed_total] at he
  obtain ⟨A,_,hb⟩ := (compatible_iff D _).mp (compatibility he)
  refine ⟨A, ⟨signed B,_,hb,he,f,fun x => ?_⟩, ?_⟩
  · simp only [Pi.sub_apply, sub_sub_cancel, Model.localPhase, Fin.sum_univ_four]
    rfl
  intro i x u hu
  apply AddMonoidHom.ext
  intro y
  rw [← polar_relabel hb, ← polar_relabel hb]
  exact alt_signed (hl _ _ _ hu _)

/-- Reverse direction of the classification for normalized actions. -/
theorem normalized_class [Finite G] (R : Model D.questions s X) :
    ∃ A, Represents D A s := by
  obtain ⟨A, h, _⟩ := normalized_selected R
  exact ⟨A, h⟩

/-- Absorb the phase at the identity into the first local factor. -/
theorem add_constant {A : Pairing G} (h : Represents D A (fun x => s x - s 0)) :
    Represents D A s := by
  obtain ⟨B,q,hB,hq,f,hf⟩ := h
  refine ⟨B,q,hB,hq,![fun a => f 0 a + s 0, f 1, f 2, f 3],fun x => ?_⟩
  change s x - q x = f 0 x.1 + s 0 + f 1 x.2 + f 2 (D.u x) + f 3 (D.v x)
  have e := hf x
  change s x - s 0 - q x = _ at e
  rw [← sub_eq_zero]
  apply Eq.trans _ (sub_eq_zero.mpr e)
  abel

theorem from_normalized [Finite G] (R : Model D.questions (fun x => s x - s 0) X) :
    ∃ A, Represents D A s := by
  obtain ⟨A, h⟩ := normalized_class R
  exact ⟨A, add_constant h⟩

end FourReverse
