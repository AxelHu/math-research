module
public import CommutingLifts.CollisionsDarts

/-!
# Full and block polynomials of the actual shifted LLT setting
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical

universe u
namespace Four

variable {V T : Type u} {C : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s m n : ℕ}


variable {c : T → Clr s}

theorem total_edges (π : Part s) (w : V → Fin m) :
    (start g c).total π w =
      ∑ p ∈ retained g c π, if w p.2 < w p.1 then 1 else 0 := by
  have h (t : ColorTable.Pairs T) :
      (if π (c t.val.1) (c t.val.2) then g.attacks w t else 0) =
      ∑ p : V × V, if π (c t.val.1) (c t.val.2) then
        (if g.original t p.1 p.2 ∧ w p.2 < w p.1 then 1 else 0) else 0 := by
    by_cases he : π (c t.val.1) (c t.val.2)
    · simp only [he,ite_true,Grid.attacks,card_filter]
    simp [he]
  change (∑ t : ColorTable.Pairs T, if π (c t.val.1) (c t.val.2) then
    g.attacks w t - 0 else 0) = _
  simp only [Nat.sub_zero,h]
  rw [sum_comm,retained,darts,filter_filter,sum_filter]
  exact sum_congr rfl fun p _ => pair_sum c π w p.1 p.2

def graph (E : Finset (V × V)) (m : ℕ) :=
  tally (alphabet m) (fun w : V → Fin m => ∏ e ∈ E, weight (varQ m) (w e.1) (w e.2))

theorem character_edges (h : Free g) (c : T → Clr s) (π : Part s) (m : ℕ) :
    Regular.character (start g c) π m = graph (retained g c π) m := by
  rw [Regular.character,as_tally,graph]
  apply congrArg (tally _)
  funext w
  rw [Grid.Setting.value,ite_eq_left (h.valid w),total_edges,map_pow,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun e _ => ?_
  simp only [weight,varQ,gt_iff_lt]
  split <;> simp

theorem graph_whole (h : Free g) (c : T → Clr s) (m : ℕ) :
    (start g c).llt (fun _ => True) m = graph (darts g) m := by
  rw [← Motion.whole_llt,character_edges h,top_retained]

def constantTerm (n m : ℕ) : Poly m := first (alphabet m) ^ n

def linearTerm (n m : ℕ) : Poly m :=
  (varQ m - 1) * (first (alphabet m) ^ (n-2) * second (alphabet m))

def affinePart (n k m : ℕ) : Poly m := constantTerm n m + k • linearTerm n m

theorem one_edge {i j : Fin n} (hn : n = 3 ∨ n = 4) (hi : i ≠ j) (m : ℕ) :
    graph {(i,j)} m = affinePart n 1 m := by
  have he : tally (alphabet m) (fun w : Fin n → Fin m => inversion (w i) (w j)) =
      first (alphabet m) ^ (n-2) * second (alphabet m) := by
    rcases hn with rfl|rfl
    · rw [single_three _ hi,show 3-2=1 by decide,pow_one]
    · exact single_four _ hi
  simp only [graph,prod_singleton,weight_eq,tally_add,tally_mul,unweighted,he,
    affinePart,one_smul,linearTerm,constantTerm]

theorem few {E : Finset (Fin n × Fin n)} (hn : n = 3 ∨ n = 4)
    (hs : E.card ≤ 1) (hl : ∀ p ∈ E, p.1 ≠ p.2) (m : ℕ) :
    graph E m = affinePart n E.card m := by
  rcases Nat.eq_zero_or_pos E.card with he|he
  · rw [card_eq_zero.mp he]
    simp only [graph,prod_empty,unweighted,affinePart,constantTerm,card_empty,zero_smul,add_zero]
  obtain ⟨⟨i,j⟩,rfl⟩ := card_eq_one.mp (show E.card=1 by omega)
  rw [card_singleton,one_edge hn (hl (i,j) (mem_singleton_self _))]

omit [Fintype C] [Fintype T] in
theorem distinct {π : Part s} {p : V × V} (h : p ∈ retained g c π) : p.1 ≠ p.2 := by
  have ht := (mem_filter.mp (mem_filter.mp h).1).2
  exact fun he => by simp [directed,he] at ht

end Four

end Collisions

end
end CommutingLifts
