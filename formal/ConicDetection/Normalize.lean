import ConicDetection.Layouts

/-!
# Four scalar coordinates for the matching space

Fix the output row zero as the common translation. At infinity each
leading coefficient agrees with the corresponding opposite one. The two
prescribed contacts with the zeroth row then determine each quadratic.
-/

namespace ConicDetection.Four

open PhaseDetection.Refinement

variable {F : Type*} [Field F] {l : Layout} {q : Sites F}
variable {X Y : Fin 4 → Quad F}

private theorem inf_match (l : Layout) (i : Fin 4) : forward l 0 i = i := by
  cases l <;> fin_cases i <;> decide

private theorem origin_match (l : Layout) : forward l 1 0 = 0 := by
  cases l <;> decide

private theorem aff_match (hm : Meets l q X Y) (t : Fin 7) (i : Fin 4) :
    eval (some (q.aff t)) (X i) = eval (some (q.aff t)) (Y (forward l t.succ i)) := by
  simpa only [Sites.pts, Fin.cons_succ] using hm t.succ i

private theorem leading (hm : Meets l q X Y) (i : Fin 4) : (X i).2.2 = (Y i).2.2 := by
  have he := hm 0 i
  rw [inf_match] at he
  exact he

private theorem origin (hm : Meets l q X Y) (hy : Y 0 = 0) :
    X 0 = axis (X 0).2.1 := by
  have hc := hm 1 0
  rw [origin_match, hy, map_zero] at hc
  change eval (some (0 : F)) (X 0) = 0 at hc
  have ha : (X 0).1 = 0 := by simpa using hc
  exact Prod.ext ha (Prod.ext rfl (by rw [leading hm, hy]; rfl))

private theorem first_column (hs : Good q) (hm : Meets l q X Y)
    (hy : Y 0 = 0) (i : Fin 3) :
    X i.succ = (X i.succ).2.2 • poly q (leftPair l i) := by
  obtain ⟨hne, ha, hb⟩ := left_hits l i
  apply two_roots (hs.affine hne)
  · rw [aff_match hm, ha, hy, map_zero]
  · rw [aff_match hm, hb, hy, map_zero]

private theorem first_row (hs : Good q) (hm : Meets l q X Y)
    (hy : Y 0 = 0) (i : Fin 3) :
    Y i.succ = axis (X 0).2.1 + (X i.succ).2.2 • poly q (rightPair i) := by
  obtain ⟨hne, ha, hb⟩ := right_hits l i
  have eq : Y i.succ - X 0 = (Y i.succ - X 0).2.2 • poly q (rightPair i) := by
    apply two_roots (hs.affine hne)
    · rw [map_sub, aff_match hm _ 0, ha, sub_self]
    · rw [map_sub, aff_match hm _ 0, hb, sub_self]
  have hlead : (Y i.succ - X 0).2.2 = (X i.succ).2.2 := by
    change (Y i.succ).2.2 - (X 0).2.2 = _
    rw [leading hm, leading hm, hy]
    exact sub_zero _
  rw [hlead] at eq
  rw [← origin hm hy, eq_sub_iff_add_eq'.mp eq.symm]

/-- Coordinates for every matched pair after translation. Nonzero defect forces
all four coefficients to be nonzero. -/
theorem normal_form (hs : Good q) (hm : Meets l q X Y)
    (hd : defect (phase F) X Y ≠ 0) :
    ∃ s h, s ≠ 0 ∧ (∀ i, h i ≠ 0) ∧ Fits l q s h := by
  classical
  have he := (meets_iff _ _ _ _).mp hm
  have disj := disjoint_rows (conic_agreement hs) (by decide) (by decide) he hd
  let A := translate (-Y 0) X
  let B := translate (-Y 0) Y
  have hB : B 0 = 0 := neg_add_cancel _
  have ht : Meets l q A B := (meets_iff _ _ _ _).mpr (he.translate_rows _)
  have hne (i) : A i ≠ 0 := by
    change -Y 0 + X i ≠ 0
    rw [ne_eq, neg_add_eq_zero]
    exact (disj i 0).symm
  let s := (A 0).2.1
  let h := fun i : Fin 3 => (A i.succ).2.2
  have ha : A = inputs l q s h := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact origin ht hB
    · simpa only [inputs, Fin.cons_succ] using first_column hs ht hB k
  have hb : B = outputs q s h := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact hB
    · simpa only [outputs, Fin.cons_succ] using first_row hs ht hB k
  refine ⟨s,h,?_,?_,?_⟩
  · intro hz
    apply hne 0
    rw [ha]
    change axis s = 0
    rw [hz]
    rfl
  · intro i hz
    apply hne i.succ
    rw [ha, inputs, Fin.cons_succ, hz, zero_smul]
  · unfold Fits
    rw [← ha, ← hb]
    exact ht

end ConicDetection.Four
