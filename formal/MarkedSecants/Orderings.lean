import Mathlib.Data.Fintype.Perm

/-! Count orderings with prescribed labels on a set of sheets.
A collision pair is prescribed as two fixed slots of an adapted ordering.
The two values at these slots can coincide after passing to the branch fiber. -/
namespace MarkedSecants

open Finset Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def orderings (e : Perm ι) (s : Finset ι) : Finset (Perm ι) :=
  univ.filter (fun f => ∀ x ∈ s, f x = e x)

theorem orderings_count (e : Perm ι) (s : Finset ι) :
    (orderings e s).card = (Fintype.card ι - s.card).factorial := by
  let relabel : Perm ι ↪ Perm ι := ⟨fun f => f.trans e, by
    intro f g h
    ext x
    exact e.injective (Equiv.congr_fun h x)⟩
  have reindex : orderings e s = (permsOfFinset sᶜ).map relabel := by
    ext f
    simp only [orderings, mem_filter, mem_univ, true_and, mem_map, mem_perms_of_finset_iff]
    constructor
    · intro h
      refine ⟨f.trans e.symm, ?_, ?_⟩
      · intro x hm
        apply mem_compl.mpr
        intro hx
        exact hm (by simp [h x hx])
      · ext x
        simp [relabel]
    · rintro ⟨g, hg, rfl⟩ x hx
      have fix : g x = x := by
        by_contra ne
        exact mem_compl.mp (hg ne) hx
      simp [relabel, fix]
  rw [reindex, card_map, card_perms_of_finset, card_compl]

theorem one_other (e : Perm ι) {i k : ι} (h : i ≠ k) :
    (orderings e {i,k}).card = (Fintype.card ι - 2).factorial := by
  rw [orderings_count]
  simp [h]

theorem prescribed_pair (e : Perm ι) {i k l : ι} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    (orderings e {i,k,l}).card = (Fintype.card ι - 3).factorial := by
  rw [orderings_count]
  simp [hik, hil, hkl]

end MarkedSecants
