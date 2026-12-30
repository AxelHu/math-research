module
public import CommutingLifts.MatroidTestsRooks

/-!
# The labelled inversions of separated skew rook strips
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions ColorTable Grid Bag

namespace Rooks

variable {s d : ℕ} {V L : Type*} [Fintype V] [LinearOrder L]
    (R : Rooks s V) (o : OrderCode s)

def inversions (w : V → L) : Bag s :=
  ∑ i, ∑ j, if R.level i = R.level j ∧ R.before o i j ∧ w j < w i
    then one s(R.tag i,R.tag j) else 0

def key (o : OrderCode s) (t : Pairs (Fin (s+1))) : Edge s :=
  s(o.symm t.val.1, o.symm t.val.2)

omit [Fintype V] in
theorem key_inj : Function.Injective (key o) := by
  intro t u he
  rw [key, key, Sym2.eq_iff] at he
  obtain ⟨a,b⟩|⟨a,b⟩ := he
  · exact Subtype.ext <| Prod.ext (o.symm.injective a) (o.symm.injective b)
  · have h := t.property
    rw [o.symm.injective a, o.symm.injective b] at h
    exact False.elim (u.property.not_ge h.le)

theorem arrow_key (i j : V) (t : Pairs (Fin (s+1))) :
    R.arrow o i j t ↔ R.level i = R.level j ∧ R.before o i j ∧
      s(R.tag i,R.tag j) = key o t := by
  rw [arrow_iff, key, Sym2.eq_iff, Sym2.eq_iff]
  simp only [Equiv.eq_symm_apply]

theorem summand (w : V → L) (i j : V) :
    (∑ t, if R.arrow o i j t ∧ w j < w i then one (key o t) else 0) =
      if R.level i = R.level j ∧ R.before o i j ∧ w j < w i
        then one s(R.tag i,R.tag j) else 0 := by
  split
  · rename_i h
    obtain ⟨he, hb, hw⟩ := h
    obtain ⟨t,ht⟩ : ∃ t, s(R.tag i,R.tag j) = key o t := by
      rcases hb with h|h
      · exact ⟨⟨(_, _),h.1⟩,by simp [key]⟩
      · exact ⟨⟨(_, _),h.1⟩,by simp [key, Sym2.eq_swap (a := R.tag j)]⟩
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · rw [ite_eq_left ⟨(R.arrow_key o i j t).mpr ⟨he,hb,ht⟩,hw⟩, ht]
    intro u _ hne
    exact ite_eq_right fun h => hne <| key_inj o
      (((R.arrow_key o i j u).mp h.1).2.2.symm.trans ht)
  · rename_i h
    refine sum_eq_zero fun t _ => ite_eq_right fun he => ?_
    obtain ⟨he',hb,_⟩ := (R.arrow_key o i j t).mp he.1
    exact h ⟨he',hb,he.2⟩

theorem multiplicities (w : V → L) :
    hist (fun i : Flats.Copies (R.setting o) w =>
      s(Flats.left (R.setting o) w i, Flats.right (R.setting o) w i)) = R.inversions o w := by
  let S := R.skew o
  rw [hist, Fintype.sum_sigma]
  change (∑ t, ∑ _ : Fin (S.grid.attacks w t - 0), one (key o t)) = _
  simp only [Nat.sub_zero, sum_const, card_univ, Fintype.card_fin]
  have hs (t : Pairs (Fin (s+1))) :
      S.grid.attacks w t • one (key o t) =
      ∑ e : V × V, if R.arrow o e.1 e.2 t ∧ w e.2 < w e.1 then one (key o t) else 0 := by
    rw [← sum_filter, sum_const]
    rfl
  simp_rw [hs]
  rw [sum_comm, Fintype.sum_prod_type]
  simp_rw [R.summand]
  rfl

open Polynomial

theorem weight_at_two (A : OnPairs s d) (w : V → L) :
    eval (2 : ℤ) (A.weight (R.setting o) w) = A.count (R.inversions o w) := by
  unfold OnPairs.weight
  rw [ite_eq_left (R.valid o w), A.at_two]
  exact congrArg A.count (R.multiplicities o w)

end Rooks

end MatroidTests

end
end CommutingLifts
