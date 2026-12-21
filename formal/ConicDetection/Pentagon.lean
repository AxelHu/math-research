import ConicDetection.Tangencies

/-!
# The fifth-root obstruction to a specific extension of the J tangency

We reorder the seven points, change projective coordinates, and construct
a J extension. Away from the harmonic exception, the new coordinate
collides exactly when the parameter is a nontrivial fifth root.
Excluding extensions in other orders is a separate finite certificate.
-/

namespace ConicDetection.Four.Pentagon

variable {F : Type*} [Field F] {x : F}

def phi (x : F) := x^4+x^3+x^2+x+1

def extend (x : F) : Sites F :=
  ⟨x^4,-x^3/(x^2+x+1),-x^2,-x*(x^2+x+1),x^4/(x^4+x^2+1)⟩

def changeFrame (x : F) : Frame F :=
  let c := (familyJ x).c
  ⟨1-c,0,-c,1⟩

noncomputable def reorder : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective ![0,5,2,3,1,6,4] (by
    apply Finite.injective_iff_bijective.mp
    unfold Function.Injective
    decide)

private theorem pole (hq : x^2+x+1 ≠ 0) (ht : x^2-x+1 ≠ 0) : x^4+x^2+1 ≠ 0 := by
  rw [show x^4+x^2+1 = (x^2+x+1)*(x^2-x+1) by ring]
  exact mul_ne_zero hq ht

theorem extension_chart (hq : x^2+x+1 ≠ 0) (ht : x^2-x+1 ≠ 0) : Chart .J (extend x) := by
  have hh : x*(x+1)+1 ≠ 0 := by convert hq using 2; ring
  have hm : x^2*(x^2+1)+1 ≠ 0 := by convert pole hq ht using 2; ring
  simp only [Chart, extend]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hm,hh] <;> ring

theorem fifth_root (h : phi x = 0) : x^5 = 1 := by
  unfold phi at h
  linear_combination (x-1)*h

theorem extension_collisions (hq : x^2+x+1 ≠ 0) (ht : x^2-x+1 ≠ 0) :
    let q := extend x
    let m := x^4+x^2+1
    m*(q.e-1) = -(x^2+1) ∧
    m*(q.e-q.a) = -x^6*(x^2+1) ∧
    m*(q.e-q.b) = x^3*(x^2+1) ∧
    m*(q.e-q.c) = x^2*(x^2+1)^2 ∧
    m*(q.e-q.d) = x*(x^2+1)*phi x := by
  have hh : x*(x+1)+1 ≠ 0 := by convert hq using 2; ring
  have hm : x^2*(x^2+1)+1 ≠ 0 := by convert pole hq ht using 2; ring
  simp only [extend, phi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp [hm,hh] <;> ring

variable [DecidableEq F]

theorem change_of_order (hp : x+1 ≠ 0) (hr : x^2+1 ≠ 0) (hq : x^2+x+1 ≠ 0) :
    (changeFrame x).det ≠ 0 ∧
    (changeFrame x).act ∘ front (familyJ x) ∘ reorder = front (extend x) := by
  have hh : x*(x+1)+1 ≠ 0 := by convert hq using 2; ring
  have hz : 1 - (familyJ x).c ≠ 0 := by
    intro h
    apply hq
    simp only [familyJ] at h
    field_simp at h
    linear_combination h
  have hact (t : F) :
      (changeFrame x).act (some t) = some ((t-(familyJ x).c)/(1-(familyJ x).c)) := by
    simp [Frame.act, changeFrame, Frame.top, Frame.bot, first, second, hz]
    rw [sub_eq_neg_add t]
  constructor
  · simpa [changeFrame, Frame.det] using hz
  funext i
  fin_cases i
  · change (changeFrame x).act none = none
    simp [Frame.act, changeFrame, Frame.top, first, second]
  all_goals
    change (changeFrame x).act (some _) = some _
    rw [hact]
    apply congrArg some
    rw [div_eq_iff hz]
    simp [extend, familyJ, Sites.aff] <;> field_simp [hp,hr,hh] <;> ring


omit [DecidableEq F] in
private theorem good_of_front {q : Sites F} (h : Function.Injective (front q))
    (h0 : q.e ≠ 0) (h1 : q.e ≠ 1) (ha : q.e ≠ q.a)
    (hb : q.e ≠ q.b) (hc : q.e ≠ q.c) (hd : q.e ≠ q.d) : Good q := by
  have hall (i : Fin 7) : q.pts (Fin.last 7) ≠ q.pts i.castSucc := by
    fin_cases i
    · exact Option.some_ne_none q.e
    · exact fun he => h0 (Option.some.inj he)
    · exact fun he => h1 (Option.some.inj he)
    · exact fun he => ha (Option.some.inj he)
    · exact fun he => hb (Option.some.inj he)
    · exact fun he => hc (Option.some.inj he)
    · exact fun he => hd (Option.some.inj he)
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine Fin.lastCases (fun _ => rfl) (fun t he => (hall t he).elim) j
  · refine Fin.lastCases (fun he => (hall k he.symm).elim) (fun t he => ?_) j
    exact congrArg Fin.castSucc (h he)

omit [DecidableEq F] in
theorem extension_good (h0 : x ≠ 0) (hr : x^2+1 ≠ 0)
    (hq : x^2+x+1 ≠ 0) (ht : x^2-x+1 ≠ 0) (hi : Function.Injective (front (extend x))) :
    Good (extend x) ↔ phi x ≠ 0 := by
  obtain ⟨h1,ha,hb,hc,hd⟩ := extension_collisions hq ht
  have hm := pole hq ht
  constructor
  · intro h hz
    rw [hz,mul_zero] at hd
    exact h.de.symm (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hm))
  intro h
  refine good_of_front hi (div_ne_zero (pow_ne_zero 4 h0) hm) ?_ ?_ ?_ ?_ ?_
  · exact sub_ne_zero.mp (right_ne_zero_of_mul (h1 ▸ neg_ne_zero.mpr hr))
  · apply sub_ne_zero.mp
    apply right_ne_zero_of_mul
    rw [ha]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 6 h0)) hr
  · apply sub_ne_zero.mp
    apply right_ne_zero_of_mul
    rw [hb]
    exact mul_ne_zero (pow_ne_zero 3 h0) hr
  · apply sub_ne_zero.mp
    apply right_ne_zero_of_mul
    rw [hc]
    exact mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 hr)
  · apply sub_ne_zero.mp
    apply right_ne_zero_of_mul
    rw [hd]
    exact mul_ne_zero (mul_ne_zero h0 hr) h

/-- One of three conclusions holds on the repeated J locus. The original
set has an explicit harmonic quartet, the parameter solves Φ₅, or the
seven ordered points extend to a full J configuration in the new frame. -/
theorem alternatives {q : Sites F} (hi : Function.Injective (front q))
    (he : q.e = q.d) (hc : Chart .J q) :
    let x := (q.b-1)/(q.d-1)-1
    q.a = -1 ∨ phi x = 0 ∨
      ((changeFrame x).det ≠ 0 ∧
       (changeFrame x).act ∘ front q ∘ reorder = front (extend x) ∧
       Good (extend x) ∧ Chart .J (extend x)) := by
  obtain ⟨a,b,c,d,e⟩ := q
  change e = d at he
  subst e
  have hd : d ≠ 1 := fun he => hi.ne (by decide : (6 : Fin 7) ≠ 2) (congrArg some he)
  have hb : b ≠ 1 := fun he => hi.ne (by decide : (4 : Fin 7) ≠ 2) (congrArg some he)
  have ha : a ≠ 0 := fun he => hi.ne (by decide : (3 : Fin 7) ≠ 1) (congrArg some he)
  let x := (b-1)/(d-1)-1
  obtain ⟨hp,hr,hq,hj⟩ := tangent_J hd hb ha hc
  have hx : a = x^3 := congrArg Sites.a hj
  have h0 : x ≠ 0 := by
    intro hz
    exact ha (by rw [hx,hz,zero_pow (by decide : 3 ≠ 0)])
  by_cases ht : x^2-x+1 = 0
  · left
    change a = -1
    linear_combination hx + (x+1)*ht
  right
  by_cases hm : phi x = 0
  · exact Or.inl hm
  obtain ⟨hg,hu⟩ := change_of_order hp hr hq
  rw [← hj] at hu
  have hinj : Function.Injective (front (extend x)) :=
    hu ▸ (Frame.injective _ hg).comp (hi.comp reorder.injective)
  exact Or.inr ⟨hg, hu, (extension_good h0 hr hq ht hinj).mpr hm, extension_chart hq ht⟩

end ConicDetection.Four.Pentagon
