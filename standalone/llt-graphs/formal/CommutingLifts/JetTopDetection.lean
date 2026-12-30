module
public import CommutingLifts.JetTopSupport
public import CommutingLifts.JetTopStandard

/-!
# Sharp top bound and detection of a nonzero top array on a standard tableau
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

variable {K : Type*} [AddCommGroup K] {r : ℕ}

/-- At the top degree there must be a nonvanishing ballot word.
The inequality and the equality test are proved in the same induction. -/
theorem cut_detect {I : Finset ℕ} {F : ArrayOf K} {h : Shape r} {d : ℕ}
    (hh : Antitone h) (size : (∑ i, h i) = I.card)
    (hf : Cut h I F) (hpure : Pure I d F) (hne : F ≠ 0) :
    d ≤ top h ∧ (d = top h → ∃ a, Standard h I a ∧ F a ≠ 0) := by
  induction I using Finset.strongInductionOn generalizing F h d with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with hi | hI
    · subst I
      obtain ⟨a, ha⟩ := exists_entry hne
      have hd := hpure a ha
      rw [sum_empty] at hd
      exact ⟨hd ▸ Nat.zero_le _, fun _ => ⟨a, standard_empty size a, ha⟩⟩
    let i := I.max' hI
    have inside : i ∈ I := max'_mem _ _
    obtain ⟨k, hpos, alive, van⟩ := hf.slice hh hne inside
    obtain ⟨p, hkp, he, hsmall⟩ := last_equal h hh k
    have hpp : 0 < h p := he ▸ hpos
    have cut := hf.delete inside hh p k he hpp van
    have csize : (∑ j, trim h p j) = (I.erase i).card := by
      have := trim_size h p hpp
      have := card_erase_add_one inside
      omega
    obtain ⟨hk, next⟩ := erase_pure inside hpure van alive
    obtain ⟨ineq, choose⟩ :=
      ih (I.erase i) (erase_ssubset inside) hsmall csize cut next alive
    have inc := trim_top h p hpp
    refine ⟨by omega, ?_⟩
    intro eq
    have same : p = k := Fin.ext (by omega)
    subst p
    obtain ⟨a, ballot, nonzero⟩ := choose (by omega)
    exact ⟨a + bump i k.val, standard_insert inside (fun j hj => le_max' I j hj)
      hh _ hpos (leading_slot van a nonzero) ballot, nonzero⟩

theorem row_detect {I : Finset ℕ} {F : ArrayOf K} {h : Shape r} {d : ℕ}
    (hh : Antitone h) (hb : EvenRows h) (size : (∑ i, h i) = I.card)
    (nil : ∀ i ∈ I, lower i r F = 0)
    (row : ∀ j, 0 < j → elem I j F = 0)
    (hpure : Pure I d F) (hne : F ≠ 0) :
    d ≤ top h ∧ (d = top h → ∃ a, Standard h I a ∧ F a ≠ 0) :=
  cut_detect hh size (balanced_cut hb size nil row) hpure hne

theorem row_zero {I : Finset ℕ} {F : ArrayOf K} {h : Shape r}
    (hh : Antitone h) (hb : EvenRows h) (size : (∑ i, h i) = I.card)
    (nil : ∀ i ∈ I, lower i r F = 0)
    (row : ∀ j, 0 < j → elem I j F = 0)
    (hpure : Pure I (top h) F)
    (kill : ∀ a, Standard h I a → F a = 0) : F = 0 := by
  by_contra hne
  obtain ⟨a, ha, hfa⟩ := (row_detect hh hb size nil row hpure hne).2 rfl
  exact hfa (kill a ha)

end JetTop

end
end CommutingLifts
