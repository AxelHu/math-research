import PrimeObstruction.Quotient

noncomputable section
namespace PrimeObstruction.Series.Word

open Finset Integral
variable {ι : Type*}

variable [LinearOrder ι] {u v : List ι} {a b : ℤ} {F G : Coeff ι}

/-- All smaller homogeneous components vanish, and the first
    permitted word in degree |u| has prescribed value a. -/
structure Starts (F : Coeff ι) (u : List ι) (a : ℤ) : Prop where
  below : Below F u.length
  earlier : ∀ z : List ι, z.length = u.length → z < u → F (delta z) = 0
  value : F (delta u) = a

lemma append_strict {u' : List ι} (he : u.length = u'.length) (hl : u < u')
    (v v' : List ι) : u ++ v < u' ++ v' := by
  induction u generalizing u' with
  | nil =>
    have h : u' = [] := List.length_eq_zero_iff.mp he.symm
    exact (lt_irrefl _ (h ▸ hl : ([] : List ι) < [])).elim
  | cons x u ih =>
    cases u' with
    | nil => simp at he
    | cons y u' =>
      rcases List.cons_lt_cons_iff.mp hl with h | ⟨rfl,h⟩
      · exact List.cons_lt_cons_iff.mpr (.inl h)
      · exact cons_strict x (ih (by simpa using he) h)

lemma Starts.prod (hf : Starts F u a) (hg : Starts G v b) :
    Starts (Word.prod F G) (u++v) (a*b) where
  below := by rw [List.length_append]; exact prod_below hf.below hg.below
  earlier := by
    intro z he hl
    rw [List.length_append] at he
    rw [prod_first hf.below hg.below he.le]
    have ht : (z.take u.length).length = u.length := by
      rw [List.length_take]; omega
    have hd : (z.drop u.length).length = v.length := by
      rw [List.length_drop]; omega
    by_cases lt : z.take u.length < u
    · rw [hf.earlier _ ht lt, zero_mul]
    by_cases lt' : z.drop u.length < v
    · rw [hg.earlier _ hd lt', mul_zero]
    exfalso
    apply hl.not_ge
    calc
      u ++ v ≤ z.take u.length ++ z.drop u.length := by
        rcases (le_of_not_gt lt).eq_or_lt with h | h
        · rw [← h]
          rcases (le_of_not_gt lt').eq_or_lt with e | e
          · rw [e]
          · exact (prepend_strict _ e).le
        · exact (append_strict ht.symm h _ _).le
      _ = z := List.take_append_drop _ _
  value := by
    rw [prod_first hf.below hg.below (by simp), List.take_left, List.drop_left,
      hf.value, hg.value]

lemma bracket {s t : Signed ι} (hf : Starts (part s) u a)
    (hg : Starts (part t) v b) (h : u++v < v++u) :
    Starts (part (s ++ t ++ reverse (t ++ s))) (u++v) (a*b) := by
  have he : (u++v).length = (v++u).length := by simp [add_comm]
  have hc (z : List ι) (hl : z.length ≤ (u++v).length) :=
    part_commutator hf.below hg.below (z := z) (by simpa using hl)
  constructor
  · intro z hz
    rw [hc z hz.le, (hf.prod hg).below z hz, (hg.prod hf).below z (hz.trans_eq he),
      sub_zero]
  · intro z hz hlt
    rw [hc z hz.le, (hf.prod hg).earlier z hz hlt,
      (hg.prod hf).earlier z (hz.trans he) (hlt.trans h), sub_zero]
  · rw [hc _ le_rfl, (hf.prod hg).value, (hg.prod hf).earlier _ he h, sub_zero]

theorem leading_word (h : Leading u) : ∃ w : Signed ι, Starts (part w) u 1 := by
  induction h with
  | one x =>
    refine ⟨[(x,true)], part_below_one _, ?_, ?_⟩
    · intro z he hl
      cases z with
      | nil => simp at he
      | cons y z =>
        have hz : z = [] := List.length_eq_zero_iff.mp (by simpa using he)
        subst z
        have hn : x ≠ y := by rintro rfl; exact (lt_irrefl _ hl)
        rw [delta_cons, delta_nil, part_cons]
        change coefficient [basis ℤ y] [(x,true)] = 0
        rw [coefficient_forward]
        simp only [basis, if_neg hn, zero_mul, add_zero]
        rfl
    · rw [delta_cons, delta_nil, part_cons]
      change coefficient [basis ℤ x] [(x,true)] = 1
      rw [coefficient_forward]
      simp only [basis, ↓reduceIte, one_mul]
      rfl
  | bracket _ _ h ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := jh
    exact ⟨_, by simpa using bracket hs ht h⟩

end PrimeObstruction.Series.Word
