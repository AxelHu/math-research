module
public import CommutingLifts.MatroidTestsSmall
public import CommutingLifts.MatroidTestsForest

/-!
# One cell per color detects the whole spanning predicate
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Bag

namespace Rooks

variable {s : ℕ} {V : Type*} [Fintype V] (R : Rooks s V) (o : OrderCode s)

theorem inversion_support (w : V → Fin 2) (e : Edge s) :
    e ∈ used (R.inversions o w) ↔
      ∃ i j : V, R.level i = R.level j ∧ R.before o i j ∧ w j < w i ∧
        s(R.tag i,R.tag j) = e := by
  simp only [used, Set.mem_ofPred_eq, inversions, Finset.sum_apply, ite_apply, one,
    Pi.zero_apply, Nat.pos_iff_ne_zero, ne_eq, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    mem_univ, forall_true_left, not_forall]
  simp [ite_eq_right_iff]

open Graphic

def cliques (p : Part s) : Rooks s (Clr s) where
  tag := id
  level i := (o (target p i)).val
  bit _ := 0
  unique _ _ h _ := h

theorem same_level (p : Part s) (i j : Clr s) :
    (cliques o p).level i = (cliques o p).level j ↔ p i j := by
  constructor
  · intro he
    have ht : target p i = target p j := o.injective (Fin.ext he)
    have hi := to_root p i
    rw [ht] at hi
    exact p.trans hi (p.symm (to_root p j))
  · intro he
    exact congrArg (fun x => (o x).val) (root_relation p i j he)

theorem upper (p : Part s) (w : Clr s → Fin 2) :
    used ((cliques o p).inversions o w) ⊆ edges p := by
  intro e he
  obtain ⟨i,j,h,hb,_,rfl⟩ := ((cliques o p).inversion_support o w e).mp he
  exact ⟨fun hij => (cliques o p).irreflexive o j ((show i = j from hij) ▸ hb),
    (same_level o p i j).mp h⟩

/-- The first member of each block has the high letter, and all others
have the low letter. The inversions in that block contain its full star. -/
def high (p : Part s) (i : Clr s) : Fin 2 :=
  if ∀ j, p i j → o i ≤ o j then 1 else 0

theorem lower (p q : Part s)
    (h : used ((cliques o p).inversions o (high o p)) ⊆ edges q) : p ≤ q := by
  intro i j hij
  let C := univ.filter fun a => p i a
  obtain ⟨k,hk,hmin⟩ := exists_min_image C o ⟨i,mem_filter.mpr ⟨mem_univ _,p.refl i⟩⟩
  have hik := (mem_filter.mp hk).2
  have h₀ : high o p k = 1 := ite_eq_left fun a ha =>
    hmin a (mem_filter.mpr ⟨mem_univ _, p.trans hik ha⟩)
  have star (a : Clr s) (ha : p i a) : q k a := by
    rcases (hmin a (mem_filter.mpr ⟨mem_univ _, ha⟩)).eq_or_lt with he|hlt
    · rw [o.injective he]
    have h₁ : high o p a = 0 := ite_eq_right fun hm =>
      hlt.not_ge (hm k (p.trans (p.symm ha) hik))
    refine ((edge_mem q k a).mp ?_).2
    apply h
    rw [inversion_support]
    exact ⟨k,a,(same_level o p k a).mpr (p.trans (p.symm hik) ha),.inl ⟨hlt,rfl⟩,
      by rw [h₀,h₁]; decide, rfl⟩
  exact q.trans (q.symm (star i (p.refl i))) (star j hij)

end Rooks

end MatroidTests

end
end CommutingLifts
