module
public import CommutingLifts.FusionMinorsCross
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic

/-!
# An uncrossed system preserving every side and any one prescribed diagonal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Polygon

variable {n : ℕ}

abbrev System (n : ℕ) := Multiset (Chord n)

def dist (M : System n) (x y : Fin n) : ℕ :=
  (M.map fun e => cut e x y).sum

theorem two (a b : Chord n) (M : System n) (x y : Fin n) :
    dist (a ::ₘ b ::ₘ M) x y = (cut a x y + cut b x y) + dist M x y := by
  simp [dist, Nat.add_assoc]

def Crosses (M : System n) : Prop :=
  ∃ (a b c d : Fin n) (N : System n),
    a < b ∧ b < c ∧ c < d ∧ M = (a,c) ::ₘ (b,d) ::ₘ N

def mass (M : System n) : ℕ := ∑ x, ∑ y, dist M x y

def Refines (M N : System n) (p q : Fin n) : Prop :=
  (∀ x y, dist N x y ≤ dist M x y) ∧
  (∀ x y, dist N x y % 2 = dist M x y % 2) ∧
  (∀ x y, Adjacent x y → dist N x y = dist M x y) ∧
  dist N p q = dist M p q

theorem Refines.trans {M N L : System n} {p q : Fin n}
    (h : Refines M N p q) (g : Refines N L p q) : Refines M L p q :=
  ⟨fun x y => le_trans (g.1 x y) (h.1 x y),
   fun x y => (g.2.1 x y).trans (h.2.1 x y),
   fun x y t => (g.2.2.1 x y t).trans (h.2.2.1 x y t),
   g.2.2.2.trans h.2.2.2⟩

theorem improvement {M N : System n}
    (le : ∀ x y, dist N x y ≤ dist M x y)
    (lt : ∃ x y, dist N x y < dist M x y) :
    mass N < mass M := by
  unfold mass
  apply sum_lt_sum (fun x _ => sum_le_sum (fun y _ => le x y))
  obtain ⟨x, y, h⟩ := lt
  exact ⟨x, mem_univ _, sum_lt_sum (fun z _ => le x z) ⟨y, mem_univ _, h⟩⟩

theorem one_step (p q : Fin n) {M : System n} (h : Crosses M) :
    ∃ L, Refines M L p q ∧ mass L < mass M := by
  obtain ⟨a,b,c,d,N,hab,hbc,hcd,rfl⟩ := h
  obtain ⟨s, hs⟩ := either (arc a b c d p) (arc a b c d q)
  let M := (a,c) ::ₘ (b,d) ::ₘ N
  let L := first a b c d s ::ₘ second a b c d s ::ₘ N
  have eq (x y : Fin n) : dist M x y = dist L x y +
      if opposite s (arc a b c d x) (arc a b c d y) then 2 else 0 := by
    unfold M L
    rw [two, two, resolve hab hbc hcd s]
    omega
  have low (x y) : dist L x y ≤ dist M x y := by rw [eq]; omega
  change ∃ L, Refines M L p q ∧ mass L < mass M
  refine ⟨L, ⟨low, ?_, ?_, ?_⟩, improvement low ?_⟩
  · intro x y
    rw [eq]
    split <;> omega
  · intro x y hxy
    rw [eq, preserve hab hbc hcd s hxy]
    simp
  · rw [eq, hs]
    simp
  · obtain ⟨x,y,hxy⟩ := decrease hab hbc hcd s
    exact ⟨x,y, by rw [eq, hxy]; simp⟩

theorem uncross (p q : Fin n) (M : System n) :
    ∃ L, Refines M L p q ∧ ¬Crosses L := by
  induction M using (measure mass).wf.induction with
  | h M ih =>
    by_cases hm : Crosses M
    · obtain ⟨N, h, lt⟩ := one_step p q hm
      obtain ⟨L, g, done⟩ := ih N lt
      exact ⟨L, h.trans g, done⟩
    · exact ⟨M, ⟨fun _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩, hm⟩

end Polygon

end FusionMinors

end
end CommutingLifts
