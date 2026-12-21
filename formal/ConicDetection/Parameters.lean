import ConicDetection.Cells

/-!
# Parameter bounds underlying the counting argument

These are upper bounds on the ordered normalized loci. Removing the
collision and pole loci and determining the generic multiplicities
are separate steps in the paper.
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F] {q : Sites F}

/-- A normalized ordered set satisfying one particular layout. -/
abbrev Locus (l : Layout) (F : Type*) [Field F] := {q : Sites F // Good q ∧ Chart l q}

private theorem denominator_H (hs : Good q) (h : Chart .H q) : 2*q.b-1 ≠ 0 := by
  intro hz
  apply hs.b0
  rw [← h.2, hz, mul_zero]

theorem denominator_I (hs : Good q) (h : Chart .I q) : q.c+(q.c-2)*q.e ≠ 0 := by
  intro hz
  have hh : q.d*(q.c+(q.c-2)*q.e) = q.c^2-q.e := h.2.2
  rw [hz, mul_zero] at hh
  have he : q.c^2 = q.e := sub_eq_zero.mp hh.symm
  rw [← he] at hz
  apply mul_ne_zero hs.c0 (pow_ne_zero 2 (sub_ne_zero.mpr hs.c1))
  linear_combination hz

theorem denominators_J (hs : Good q) (h : Chart .J q) :
    q.b*q.d-2*q.d+1 ≠ 0 ∧ q.b*q.d-2*q.b+1 ≠ 0 := by
  constructor
  · intro hz
    have he : q.c*(q.b*q.d-2*q.d+1) = q.d*(q.b-q.d) := h.2.1
    rw [hz, mul_zero] at he
    exact mul_ne_zero hs.d0 (sub_ne_zero.mpr hs.bd) he.symm
  · intro hz
    have he : q.e*(q.b*q.d-2*q.b+1) = q.b*(q.d-q.b) := h.2.2
    rw [hz, mul_zero] at he
    exact mul_ne_zero hs.b0 (sub_ne_zero.mpr hs.bd.symm) he.symm

theorem parameters_H : Function.Injective
    (fun t : Locus .H F => (t.val.a, t.val.b, t.val.c)) := by
  rintro ⟨⟨a,b,c,d,e⟩,hs,h⟩ ⟨⟨a',b',c',d',e'⟩,_,h'⟩ heq
  change (a,b,c) = (a',b',c') at heq
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
  have hd : d = d' := h.1.trans h'.1.symm
  have he : e = e' := mul_right_cancel₀ (denominator_H hs h) (h.2.trans h'.2.symm)
  subst d' e'
  rfl

theorem parameters_I : Function.Injective
    (fun t : Locus .I F => (t.val.c, t.val.e)) := by
  rintro ⟨⟨a,b,c,d,e⟩,hs,h⟩ ⟨⟨a',b',c',d',e'⟩,_,h'⟩ heq
  change (c,e) = (c',e') at heq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have hd : d = d' := mul_right_cancel₀ (denominator_I hs h) (h.2.2.trans h'.2.2.symm)
  subst d'
  have ha : a = a' := h.2.1.trans h'.2.1.symm
  subst a'
  have hb : b = b' := mul_right_cancel₀ hs.c0 (h.1.symm.trans h'.1)
  subst b'
  rfl

theorem parameters_J : Function.Injective
    (fun t : Locus .J F => (t.val.b, t.val.d)) := by
  rintro ⟨⟨a,b,c,d,e⟩,hs,h⟩ ⟨⟨a',b',c',d',e'⟩,_,h'⟩ heq
  change (b,d) = (b',d') at heq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  obtain ⟨hR,hT⟩ := denominators_J hs h
  have ha : a = a' := h.1.trans h'.1.symm
  have hc : c = c' := mul_right_cancel₀ hR (h.2.1.trans h'.2.1.symm)
  have he : e = e' := mul_right_cancel₀ hT (h.2.2.trans h'.2.2.symm)
  subst a' c' e'
  rfl

theorem parameters_K : Function.Injective
    (fun t : Locus .K F => (t.val.c, t.val.e)) := by
  rintro ⟨⟨a,b,c,d,e⟩,hs,h⟩ ⟨⟨a',b',c',d',e'⟩,_,h'⟩ heq
  change (c,e) = (c',e') at heq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have ha : a = a' := mul_right_cancel₀ hs.c0 (h.1.trans h'.1.symm)
  have hb : b = b' := mul_right_cancel₀ hs.e0 (h.2.1.trans h'.2.1.symm)
  have hd : d = d' := h.2.2.trans h'.2.2.symm
  subst a' b' d'
  rfl

theorem locus_bounds (F : Type*) [Field F] [Fintype F] :
    Nat.card (Locus .H F) ≤ Fintype.card F ^ 3 ∧
    Nat.card (Locus .I F) ≤ Fintype.card F ^ 2 ∧
    Nat.card (Locus .J F) ≤ Fintype.card F ^ 2 ∧
    Nat.card (Locus .K F) ≤ Fintype.card F ^ 2 := by
  have ht : Nat.card (F × F × F) = Fintype.card F ^ 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
    ring
  have hp : Nat.card (F × F) = Fintype.card F ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, sq]
  rw [← ht, ← hp]
  exact ⟨Nat.card_le_card_of_injective _ parameters_H,
    Nat.card_le_card_of_injective _ parameters_I,
    Nat.card_le_card_of_injective _ parameters_J,
    Nat.card_le_card_of_injective _ parameters_K⟩

end ConicDetection.Four
