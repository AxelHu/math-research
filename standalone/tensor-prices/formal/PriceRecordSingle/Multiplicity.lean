module

public import PriceRecordSingle.Conclusion

/-! Unequal multiplicities at the readouts. A surjection from the
physical stations onto the logical columns may have any fiber sizes.
The exact comparison is insensitive to all of them. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.RecordArity Finset

variable {R J T A B C D : Type*} [Fintype R] [Fintype J] [Fintype T]
  {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}
  {π : T → J}

def repeatColumns (π : T → J) (r : A → J → C) (x : A) (t : T) : C :=
  r x (π t)

omit [Fintype R] [Fintype J] [Fintype T] in
theorem repeat_separates (hπ : Function.Surjective π) (hs : Function.Injective s) :
    Function.Injective (repeatColumns π s) := by
  intro x y h
  apply hs
  funext j
  obtain ⟨t,rfl⟩ := hπ j
  exact congrFun h t

omit [Fintype R] [Fintype J] [Fintype T] in
theorem repeat_erasure (hπ : Function.Surjective π) (hs : Erasure s) :
    Erasure (repeatColumns π s) := by
  intro t x y h
  apply hs (π t)
  intro j hj
  obtain ⟨u,rfl⟩ := hπ j
  exact h u (fun he => hj (congrArg π he))

/-- The record permutations do not change. Sum the phases in each
fiber in one direction and place the entire phase on a chosen copy
in the other. -/
theorem repeat_witnesses (hπ : Function.Surjective π) (u : R → A ≃ B) :
    (∃ e, Witnesses (repeatColumns π r) (repeatColumns π s) f g u e) ↔
      ∃ e, Witnesses r s f g u e := by
  obtain ⟨d,hd⟩ := hπ.hasRightInverse
  constructor
  · rintro ⟨e,a,b,he,hb⟩
    refine ⟨e ∘ d,a,fun j c => ∑ t ∈ univ.filter (fun t => π t = j), b t c,?_,?_⟩
    · intro x j
      simpa only [repeatColumns,hd j,Function.comp_apply] using he x (d j)
    intro x
    rw [hb]
    congr 1
    rw [← sum_fiberwise univ π (fun t => b t (repeatColumns π r x t))]
    refine sum_congr rfl fun j _ => sum_congr rfl fun t ht => ?_
    rw [repeatColumns,(mem_filter.mp ht).2]
  rintro ⟨e,a,b,he,hb⟩
  refine ⟨e ∘ π,a,fun t c => if d (π t) = t then b (π t) c else 0,
    fun x t => he x (π t),fun x => ?_⟩
  rw [hb]
  congr 1
  rw [← sum_fiberwise univ π (fun t => if d (π t) = t then
    b (π t) (repeatColumns π r x t) else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (d j) (mem_filter.mpr ⟨mem_univ _,hd j⟩)]
  · rw [repeatColumns,hd j,ite_eq_left rfl]
  intro t ht hne
  exact ite_eq_right (fun he => hne (by rw [← he,(mem_filter.mp ht).2]))

omit [Fintype R] [Fintype J] [Fintype T] in
/-- Every physical erasure is harmless if the corresponding
logical column is recoverable or another copy of it survives. -/
theorem repeat_protected (hπ : Function.Surjective π) (hs : Function.Injective s)
    (hk : ∀ t, (∃ u, u ≠ t ∧ π u = π t) ∨
      ∀ x y, (∀ j, j ≠ π t → s x j = s y j) → x = y) :
    Erasure (repeatColumns π s) := by
  intro t x y h
  have ha (j : J) (hj : j ≠ π t) : s x j = s y j := by
    obtain ⟨u,rfl⟩ := hπ j
    exact h u (fun he => hj (congrArg π he))
  rcases hk t with ⟨u,hu,he⟩|he
  · apply hs
    funext j
    by_cases hj : j = π t
    · rw [hj,← he]
      exact h u hu
    exact ha j hj
  exact he x y ha

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq R] [DecidableEq J] [DecidableEq T] [Nonempty A]

omit [DecidableEq J] in
/-- Protecting only the indispensable readouts suffices for the
monomial criterion on the original columns. -/
theorem comparison_protected (hπ : Function.Surjective π)
    (hs : Function.Injective s) (hd : Erasure (repeatColumns π s)) :
    Comparison (repeatColumns π r) (repeatColumns π s) f g ↔
      ∃ u e, Witnesses r s f g u e := by
  rw [comparison_iff (repeat_separates hπ hs) hd]
  exact exists_congr (repeat_witnesses hπ)

theorem comparison_repeat (hπ : Function.Surjective π)
    (hs : Function.Injective s) (hd : Erasure s) :
    Comparison (repeatColumns π r) (repeatColumns π s) f g ↔ Comparison r s f g := by
  exact (comparison_protected hπ hs (repeat_erasure hπ hd)).trans (comparison_iff hs hd).symm

end PhasePrices.RecordSingle
