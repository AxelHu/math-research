import ConicDetection.Seven

/-!
# Rational parametrizations of both double-root loci

We parametrize solutions of the chart equations with e = d. The forward
identities use only the displayed denominator assumptions. The inverse
is unique on configurations of seven distinct sites.
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F] {a b c d : F}

def familyI (r : F) : Sites F :=
  let d := r^2 / (r+1)
  let c := r*(r-1)
  ⟨d^2,d^2/c,c,d,d⟩

def familyJ (x : F) : Sites F :=
  ⟨x^3,-x*(x+1),x^3/((x+1)*(x^2+1)),-x^2/(x+1),-x^2/(x+1)⟩

theorem familyI_chart {r : F} (hp : r+1 ≠ 0) (hc : r*(r-1) ≠ 0) :
    Chart .I (familyI r) := by
  simp only [familyI, Chart]
  refine ⟨(div_mul_cancel₀ _ hc).symm, sq _, ?_⟩
  field_simp
  ring

theorem familyJ_chart {x : F} (hp : x+1 ≠ 0) (hq : x^2+1 ≠ 0) :
    Chart .J (familyJ x) := by
  simp only [familyJ, Chart]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem tangent_I (hd : d ≠ 1) (hc : c ≠ 0) (hc' : c ≠ 1)
    (h : Chart .I ⟨a,b,c,d,d⟩) :
    let r := (c-d)/(d-1)
    r+1 ≠ 0 ∧ (⟨a,b,c,d,d⟩ : Sites F) = familyI r := by
  obtain ⟨hbc,ha,he⟩ := h
  let r := (c-d)/(d-1)
  have hr : c = d + r*(d-1) := by
    rw [show r*(d-1) = c-d from div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
    ring
  have hp : r+1 ≠ 0 := by
    intro hz
    apply hc'
    linear_combination hr + (d-1)*hz
  have hu : r^2 = (r+1)*d := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hd))
    rw [hr] at he
    linear_combination -he
  have hD : d = r^2 / (r+1) := (eq_div_iff hp).mpr (by rw [hu, mul_comm])
  have hC : c = r*(r-1) := by linear_combination hr - hu
  have hA : a = d^2 := ha.trans (sq d).symm
  have hB : b = d^2/c := (eq_div_iff hc).mpr (hbc.symm.trans hA)
  refine ⟨hp, ?_⟩
  change (⟨a,b,c,d,d⟩ : Sites F) = familyI r
  rw [hA,hB,hC,hD]
  rfl

theorem tangent_J (hd : d ≠ 1) (hb : b ≠ 1) (ha : a ≠ 0)
    (h : Chart .J ⟨a,b,c,d,d⟩) :
    let x := (b-1)/(d-1)-1
    x+1 ≠ 0 ∧ x^2+1 ≠ 0 ∧ x^2+x+1 ≠ 0 ∧ (⟨a,b,c,d,d⟩ : Sites F) = familyJ x := by
  obtain ⟨hab,hc,he⟩ := h
  let x := (b-1)/(d-1)-1
  have hx : b = 1 + (x+1)*(d-1) := by
    rw [show x+1 = (b-1)/(d-1) from sub_add_cancel _ _,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hd)]
    ring
  have hp : x+1 ≠ 0 := by
    intro hz
    apply hb
    rw [hx,hz,zero_mul,add_zero]
  have hu : (x+1)*d + x^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hd))
    rw [hx] at he
    linear_combination he
  have hD : d = -x^2 / (x+1) := (eq_div_iff hp).mpr (by linear_combination hu)
  have hB : b = -x*(x+1) := by linear_combination hx + hu
  have hA : a = x^3 := by
    rw [hab,hB,hD]
    field_simp
  have hs : x^2+x+1 ≠ 0 := by
    intro hz
    apply hb
    linear_combination hB - hz
  have hC : c*((x+1)*(x^2+1)) = x^3 := by
    apply mul_right_cancel₀ hs
    rw [hB,hD] at hc
    field_simp at hc
    linear_combination hc
  have hq : x^2+1 ≠ 0 := by
    intro hz
    exact ha (by rw [hA,← hC,hz,mul_zero,mul_zero])
  refine ⟨hp,hq,hs,?_⟩
  change (⟨a,b,c,d,d⟩ : Sites F) = familyJ x
  rw [hA,hB,hD,(eq_div_iff (mul_ne_zero hp hq)).mpr hC]
  rfl


abbrev Tangencies (l : Layout) (F : Type*) [Field F] :=
  {q : Sites F // Function.Injective (front q) ∧ q.e = q.d ∧ Chart l q}

theorem recover_I (q : Tangencies .I F) :
    q.val = familyI ((q.val.c-q.val.d)/(q.val.d-1)) := by
  obtain ⟨⟨a,b,c,d,e⟩,hi,he,h⟩ := q
  change e = d at he
  subst e
  have hd : d ≠ 1 := fun he => hi.ne (by decide : (6 : Fin 7) ≠ 2) (congrArg some he)
  have hc : c ≠ 0 := fun he => hi.ne (by decide : (5 : Fin 7) ≠ 1) (congrArg some he)
  have hc' : c ≠ 1 := fun he => hi.ne (by decide : (5 : Fin 7) ≠ 2) (congrArg some he)
  exact (tangent_I hd hc hc' h).2

theorem recover_J (q : Tangencies .J F) :
    q.val = familyJ ((q.val.b-1)/(q.val.d-1)-1) := by
  obtain ⟨⟨a,b,c,d,e⟩,hi,he,h⟩ := q
  change e = d at he
  subst e
  have hd : d ≠ 1 := fun he => hi.ne (by decide : (6 : Fin 7) ≠ 2) (congrArg some he)
  have hb : b ≠ 1 := fun he => hi.ne (by decide : (4 : Fin 7) ≠ 2) (congrArg some he)
  have ha : a ≠ 0 := fun he => hi.ne (by decide : (3 : Fin 7) ≠ 1) (congrArg some he)
  exact (tangent_J hd hb ha h).2.2.2

theorem tangency_bounds (F : Type*) [Field F] [Fintype F] :
    Nat.card (Tangencies .I F) ≤ Fintype.card F ∧
    Nat.card (Tangencies .J F) ≤ Fintype.card F := by
  rw [← Nat.card_eq_fintype_card]
  constructor
  · apply Nat.card_le_card_of_injective (fun q => (q.val.c-q.val.d)/(q.val.d-1))
    intro p q h
    exact Subtype.ext ((recover_I p).trans ((congrArg familyI h).trans (recover_I q).symm))
  · apply Nat.card_le_card_of_injective (fun q => (q.val.b-1)/(q.val.d-1)-1)
    intro p q h
    exact Subtype.ext ((recover_J p).trans ((congrArg familyJ h).trans (recover_J q).symm))

end ConicDetection.Four
