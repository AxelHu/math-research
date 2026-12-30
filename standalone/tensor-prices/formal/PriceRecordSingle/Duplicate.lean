module

public import PriceRecordSingle.Action

/-! Removing one copy of every duplicated letter. In this direction
the two copies enforce the diagonal support by themselves, so no
erasure, injectivity or surjectivity hypothesis is required. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.RecordUnitary PhasePrices.RecordArity Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {M N : J → Gate C D}

section Group

variable {r : A → J → C} {s : B → J → D}
  {f : A → UnitAddCircle} {g : B → UnitAddCircle} {V : Gate A B}

theorem common_occupied (h : RecordArity.Grouped r s f g V M N) :
    ∃ e : J → C ≃ D, Occupied r M e ∧ Occupied r N e := by
  choose e he using fun j => matching (M j)
  have hd (j : J) (x : A) (b c : D) (hb : (M j).M b (r x j) ≠ 0)
      (hc : (N j).M c (r x j) ≠ 0) : b = c := by
    obtain ⟨p,hp,ht⟩ := select_entry M (r x) j hb
    obtain ⟨q,hq,hs⟩ := select_entry N (r x) j hc
    exact hp.symm.trans ((congrFun (h.diagonal x p q ht hs) j).trans hq)
  have hn : Occupied r N e := by
    intro j x d
    obtain ⟨c,hc⟩ := (N j).support.forward (r x j)
    exact ⟨hd j x _ d (he j _),fun ha => by rw [← ha,hd j x _ c (he j _) hc]; exact hc⟩
  refine ⟨e,fun j x d => ?_,hn⟩
  exact ⟨fun hh => (hd j x d _ hh ((hn j x _).mpr rfl)).symm,fun ha => ha ▸ he j _⟩

theorem remove_copy (h : RecordArity.Grouped r s f g V M N) :
    ∃ P : J → Gate C D, Grouped r s f g V P := by
  obtain ⟨e,he,hn⟩ := common_occupied h
  obtain ⟨a,ha⟩ := he.phases
  obtain ⟨b,hb⟩ := hn.phases
  let P := fun j => Gate.monomial (e j) (a j + b j)
  have hp (x : A) (j : J) (d : D) :
      (P j).M d (r x j) = (M j).M d (r x j) * (N j).M d (r x j) := by
    rw [show P j = Gate.monomial (e j) (a j + b j) from rfl,Gate.monomial_apply]
    split
    · subst d
      rw [Pi.add_apply,wave_add,ha,hb]
    rename_i hd
    rw [not_ne_iff.mp (mt (he j x d).mp hd),zero_mul]
  refine ⟨P,fun p => ?_⟩
  have hi : source r f P p = RecordArity.source r f M N p p := by
    funext x
    simp only [source,RecordArity.source,hp]
  rw [hi,h p p]
  funext z
  simp only [RecordArity.target,target,and_self]

/-- The extra copy implements the forced permutation with no phase. -/
theorem add_copy [DecidableEq J] (h : Grouped r s f g V M) (hd : Erasure s) :
    ∃ N : J → Gate C D, RecordArity.Grouped r s f g V M N := by
  obtain ⟨e,he⟩ := h.occupied hd
  let N := fun j => Gate.monomial (e j) 0
  have hp (x : A) (j : J) (d : D) :
      (M j).M d (r x j) * (N j).M d (r x j) = (M j).M d (r x j) := by
    by_cases ha : (M j).M d (r x j) = 0
    · rw [ha,zero_mul]
    simp [N,Gate.monomial_apply,(he j x d).mp ha]
  refine ⟨N,fun p q => ?_⟩
  by_cases heq : p = q
  · subst q
    have hi : RecordArity.source r f M N p p = source r f M p := by
      funext x
      simp only [source,RecordArity.source,hp]
    rw [hi,h p]
    funext z
    simp only [RecordArity.target,target,and_self]
  have hi : RecordArity.source r f M N p q = 0 := by
    funext x
    obtain ⟨j,hj⟩ := Function.ne_iff.mp heq
    have hz : (M j).M (p j) (r x j) * (N j).M (q j) (r x j) = 0 := by
      by_cases ha : (M j).M (p j) (r x j) = 0
      · rw [ha,zero_mul]
      simp [N,Gate.monomial_apply,(he j x _).mp ha,hj]
    rw [RecordArity.source,prod_eq_zero (mem_univ j) hz,mul_zero]
    rfl
  rw [hi,Matrix.mulVec_zero]
  funext z
  exact (ite_eq_right (fun h' => heq (h'.1.symm.trans h'.2))).symm

end Group

variable [DecidableEq J] {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}
  [Nonempty A]

/-- Removing duplicate stations preserves the actual record gates. -/
theorem remove_action {U : R → Gate A B} (h : RecordArity.Action r s f g U M N) :
    ∃ P : J → Gate C D, Action r s f g U P := by
  obtain ⟨P,hp⟩ := remove_copy (RecordArity.action_iff.mp h)
  exact ⟨P,action_iff.mpr hp⟩

/-- Adding a duplicate preserves all gates already present. -/
theorem add_action {U : R → Gate A B} (h : Action r s f g U M) (hd : Erasure s) :
    ∃ N : J → Gate C D, RecordArity.Action r s f g U M N := by
  obtain ⟨N,hn⟩ := add_copy (action_iff.mp h) hd
  exact ⟨N,RecordArity.action_iff.mpr hn⟩

/-- For a target code correcting one erasure, duplication does not
change exact comparison, even on unreduced alphabets. -/
theorem comparison_iff_double (hd : Erasure s) :
    Comparison r s f g ↔
      ∃ (U : R → Gate A B) (M N : J → Gate C D), RecordArity.Action r s f g U M N := by
  constructor
  · rintro ⟨U,M,h⟩
    exact ⟨U,M,add_action h hd⟩
  rintro ⟨U,M,N,h⟩
  exact ⟨U,remove_action h⟩

end PhasePrices.RecordSingle
