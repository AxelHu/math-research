module
public import CommutingLifts.CollisionsSparse

/-!
# Extracting a genuine two-color LLT polynomial from the product at a cut
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical

namespace Four

variable {V C T : Type} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s m n : ℕ}


@[instance_reducible] def isolate (a : Clr 2) := Setoid.ker fun j => decide (j = a)

theorem isolate_iff {x y a : Clr 2} : isolate a x y ↔ (x = a ↔ y = a) := by
  rw [isolate,Setoid.ker_def,decide_eq_decide]

theorem other (a : Clr 2) : ∃ b, b ≠ a := by
  by_cases h : A = a
  · rw [← h]
    exact ⟨B,by decide⟩
  exact ⟨A,h⟩

theorem isolate_proper (a : Clr 2) : isolate a ≠ ⊤ := by
  obtain ⟨b,hb⟩ := other a
  intro he
  exact hb (isolate_iff.mp (show isolate a a b by rw [he]; trivial) |>.mp rfl)

theorem binary (D : g.Setting 2) (a : Clr 2) (m : ℕ) :
    Regular.character D (isolate a) m =
      D.llt (fun i => D.c i = a) m * D.llt (fun i => D.c i ≠ a) m := by
  let f (x : Clr 2) := decide (x = a)
  have hs : Function.Surjective f := by
    obtain ⟨b,hb⟩ := other a
    rintro (_|_)
    · exact ⟨b,by simp [f,hb]⟩
    exact ⟨a,by simp [f]⟩
  let e : Quotient (isolate a) ≃ Bool := Setoid.quotientKerEquivOfSurjective f hs
  let z (b : Bool) := D.llt (fun i => f (D.c i) = b) m
  rw [Regular.product]
  trans ∏ b, z b
  · refine Fintype.prod_equiv e _ _ fun j => ?_
    apply congrArg (fun p => D.llt p m)
    funext i
    exact propext (e.injective.eq_iff (a := Blocks.block D.c (isolate a) i) (b := j)).symm
  rw [Fintype.prod_bool]
  simp only [z,f,decide_eq_true_eq,decide_eq_false_iff_not]

theorem plain_subset (h : Free g) (c : T → Clr s) (p : T → Prop)
    (hp : ∀ e ∈ darts g, p (g.tag e.1) → ¬p (g.tag e.2)) (m : ℕ) :
    (start g c).llt p m = constantTerm (Fintype.card (g.Region p)) m := by
  have ht (u : g.Region p → Fin m) : (start g c).term u = 1 := by
    have hw : g.legal u := ⟨fun i j he => ((h _ _).1 he).elim,
      fun i j he => ((h _ _).2 he).elim⟩
    have he : (start g c).count u = 0 := by
      apply sum_eq_zero
      intro z _
      have hn : g.localInv u z = 0 := by
        apply Fintype.card_eq_zero_iff.mpr
        refine ⟨fun a => ?_⟩
        exact hp (a.val.1.val,a.val.2.val)
          (mem_filter.mpr ⟨mem_univ _,oriented a.property.1⟩)
          a.val.1.property a.val.2.property
      simp [hn]
    rw [Grid.Setting.term,ite_eq_left hw,he,pow_zero]
  rw [Grid.Setting.llt,as_tally,reindex _ (Fintype.equivFin (g.Region p))]
  simp only [ht,map_one,unweighted]
  rfl

theorem first_nonzero (h : 0 < m) : first (alphabet m) ≠ 0 := by
  intro he
  let ev := MvPolynomial.eval (fun _ : Fin m => (1 : ℤ[X]))
  have hn : ev (first (alphabet m)) = m := by simp [first,ev,alphabet]
  rw [he,map_zero] at hn
  exact (Nat.cast_ne_zero.mpr h.ne') hn.symm

end Four

end Collisions

end
end CommutingLifts
