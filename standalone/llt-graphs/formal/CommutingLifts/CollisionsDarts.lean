module
public import CommutingLifts.CollisionsWhole
public import CommutingLifts.CollisionsSmallSchur

/-!
# Reading directed edges from the actual French grids
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical

namespace Four

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s m n : ℕ}


abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℤ[X]
abbrev alphabet (m : ℕ) : Fin m → Poly m := MvPolynomial.X
abbrev varQ (m : ℕ) : Poly m := MvPolynomial.C X

/-- No order constraints on the letters. Each component may have several cells. -/
def Free (g : Grid V C T) := ∀ x y, ¬g.Vert x y ∧ ¬g.Horiz x y

omit [Fintype V] [Fintype C] [Fintype T] in
theorem Free.valid (h : Free g) {I : Type*} [LinearOrder I] (w : V → I) :
    g.Valid w :=
  ⟨fun x y hxy => ((h x y).1 hxy).elim,fun x y hxy => ((h x y).2 hxy).elim⟩

omit [Fintype T] in
theorem Free.minimum (h : Free g) (t : ColorTable.Pairs T) : g.minimum t = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (g.true_minimum t).2
  exact ⟨fun _ => 0,h.valid _,by simp [Grid.attacks]⟩

def start (g : Grid V C T) (c : T → Clr s) : g.Setting s :=
  ⟨c,fun _ => 0,fun _ => Nat.zero_le _⟩

def directed (g : Grid V C T) (u v : V) :=
  (g.tag u < g.tag v ∧ g.ct u = g.ct v) ∨
  (g.tag v < g.tag u ∧ g.ct v = g.ct u + 1)

def darts (g : Grid V C T) := univ.filter (fun p : V × V => directed g p.1 p.2)

omit [Fintype V] [Fintype C] [Fintype T] in
theorem oriented {t : ColorTable.Pairs T} {u v : V} (h : g.original t u v) :
    directed g u v := by
  rcases h with ⟨a,b,e⟩|⟨a,b,e⟩
  · exact Or.inl ⟨by rw [a,b]; exact t.property,e⟩
  · exact Or.inr ⟨by rw [a,b]; exact t.property,e⟩

omit [Fintype V] [Fintype C] [Fintype T] in
theorem oriented_iff {u v : V} :
    directed g u v ↔ ∃! t, g.original t u v := by
  constructor
  · intro h
    rcases h with ⟨hlt,he⟩|⟨hlt,he⟩
    · refine ⟨⟨(g.tag u,g.tag v),hlt⟩,Or.inl ⟨rfl,rfl,he⟩,?_⟩
      rintro t (⟨a,b,_⟩|⟨a,b,h⟩)
      · exact Subtype.ext (Prod.ext a.symm b.symm)
      omega
    · refine ⟨⟨(g.tag v,g.tag u),hlt⟩,Or.inr ⟨rfl,rfl,he⟩,?_⟩
      rintro t (⟨a,b,h⟩|⟨a,b,_⟩)
      · omega
      exact Subtype.ext (Prod.ext a.symm b.symm)
  · rintro ⟨_,h,_⟩
    exact oriented h

def retained (g : Grid V C T) (c : T → Clr s) (π : Part s) :=
  (darts g).filter fun p => π (c (g.tag p.1)) (c (g.tag p.2))

omit [Fintype C] [Fintype T] in
theorem top_retained (g : Grid V C T) (c : T → Clr s) : retained g c ⊤ = darts g := by
  exact filter_true_of_mem fun _ _ => trivial

omit [Fintype V] [Fintype C] in
theorem pair_sum (c : T → Clr s) (π : Part s) (w : V → Fin m) (u v : V) :
    (∑ t : ColorTable.Pairs T,
      if π (c t.val.1) (c t.val.2) then
        (if g.original t u v ∧ w v < w u then 1 else 0) else 0) =
      if directed g u v ∧ π (c (g.tag u)) (c (g.tag v)) then
        (if w v < w u then 1 else 0) else 0 := by
  by_cases h : directed g u v
  · obtain ⟨t,ht,hu⟩ := oriented_iff.mp h
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · have he : π (c (g.tag u)) (c (g.tag v)) ↔ π (c t.val.1) (c t.val.2) := by
        rcases ht with ⟨a,b,_⟩|⟨a,b,_⟩
        · rw [a,b]
        rw [a,b]
        exact ⟨π.symm,π.symm⟩
      simp only [h,ht,true_and,he]
    exact fun t' _ hn => by simp [show ¬g.original t' u v from fun ht' => hn (hu _ ht')]
  simp only [h,false_and,ite_false]
  exact sum_eq_zero fun z _ => by simp [show ¬g.original z u v from mt oriented h]

end Four

end Collisions

end
end CommutingLifts
