module
public import CommutingLifts.MatroidTestsQuotient

/-!
# Independent transversals and a lower bound on every transversal rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions
open scoped ENat

/-- A direction may delay the filtration on any subset of its group.
Disjointness makes a choice of one edge per direction a set of size n. -/
structure Groups (s n : ℕ) where
  group : Fin n → Set (Edge s)
  within : ∀ i, group i ⊆ edges ⊤
  nonempty : ∀ i, (group i).Nonempty
  separated : ∀ i j, i ≠ j → Disjoint (group i) (group j)

namespace Groups

variable {s d n h : ℕ} (T : Groups s n) (A B : Graphic s d)

def transversal (x : Fin n → Edge s) : Prop := ∀ i, x i ∈ T.group i

def Independent : Prop :=
  ∀ x, T.transversal x → A.M.Indep (Set.range x)

def Lower (h : ℕ) : Prop :=
  ∀ x, T.transversal x → (h : ℕ∞) ≤ A.M.eRk (Set.range x)

theorem exists_choice : ∃ x, T.transversal x :=
  Classical.axiomOfChoice T.nonempty

theorem inj {x : Fin n → Edge s} (hx : T.transversal x) : Function.Injective x := by
  intro i j he
  by_contra hn
  exact Set.disjoint_left.mp (T.separated i j hn) (hx i) (he.symm ▸ hx j)

theorem included {x : Fin n → Edge s} (hx : T.transversal x) :
    Set.range x ⊆ A.M.E := by
  rw [A.ground]
  rintro _ ⟨i,rfl⟩
  exact T.within i (hx i)

theorem count {x : Fin n → Edge s} (hx : T.transversal x) :
    (Set.range x).encard = n := by
  rw [← Set.coe_ncard_eq_encard, ← Set.fintypeCard_eq_ncard,
    ← Fintype.card_congr (Equiv.ofInjective x (T.inj hx)), Fintype.card_fin]

theorem independent_iff : T.Independent A ↔ T.Lower A n := by
  constructor
  · intro hi x hx
    rw [(hi x hx).eRk_eq_encard, T.count hx]
  · intro hl x hx
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _)]
    exact le_antisymm (A.M.eRk_le_encard _) (by rw [T.count hx]; exact hl x hx)

theorem bound (hl : T.Lower A h) : h ≤ d := by
  obtain ⟨x,hx⟩ := T.exists_choice
  exact_mod_cast (hl x hx).trans ((A.M.eRk_le_eRank _).trans A.rank.le)

theorem mono (hw : ∀ J, B.M.IsBase J → A.M.IsBase J) (hi : T.Independent B) :
    T.Independent A := by
  intro x hx
  obtain ⟨J,hJ,he⟩ := (hi x hx).exists_isBase_superset
  exact (hw J hJ).indep.subset he

def tail (T : Groups s (n+1)) : Groups s n where
  group i := T.group i.succ
  within i := T.within i.succ
  nonempty i := T.nonempty i.succ
  separated i j h := T.separated i.succ j.succ (fun e => h (Fin.succ_injective n e))

theorem tail_independent {T : Groups s (n+1)} (hi : T.Independent A) :
    T.tail.Independent A := by
  intro x hx
  obtain ⟨a,ha⟩ := T.nonempty 0
  let y : Fin (n+1) → Edge s := Fin.cons a x
  have hy : T.transversal y := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ha
    · simpa [y] using (show x j ∈ T.group j.succ from hx j)
  apply (hi y hy).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ,by simp [y]⟩

end Groups

end MatroidTests

end
end CommutingLifts
