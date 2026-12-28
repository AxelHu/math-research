module
public import CommutingLifts.CollisionsColorSlices
public import CommutingLifts.CumulantsBoundary

/-!
# Comparing every proper color restriction without an alphabet bound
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


variable {g : Grid (Fin n) C T} {c : T → Clr 2}

/-- The number of boxes of a color. -/
def sizeOfColor (g : Grid (Fin n) C T) (c : T → Clr 2) (a : Clr 2) :=
  #{i | c (g.tag i) = a}

/-- The number of attacks retained after isolating a color. -/
def opposite (g : Grid (Fin n) C T) (c : T → Clr 2) (a : Clr 2) :=
  ((darts g).filter fun p => (c (g.tag p.1) = a ↔ c (g.tag p.2) = a)).card

def clean (g : Grid (Fin n) C T) (c : T → Clr 2) :=
  ∀ e ∈ darts g, c (g.tag e.1) ≠ c (g.tag e.2)

structure Test (g : Grid (Fin n) C T) (c : T → Clr 2) : Prop extends Sparse g c where
  separate : clean g c
  occurs : ∀ a, 0 < sizeOfColor g c a

omit [Fintype C] [Fintype T] in
theorem opposite_eq (a : Clr 2) :
    (retained g c (isolate a)).card = opposite g c a := by
  apply congrArg Finset.card
  apply filter_congr
  exact fun _ _ => isolate_iff

omit [Fintype C] [Fintype T] in
theorem region_size (a : Clr 2) :
    Fintype.card (g.Region (fun i => c i = a)) = sizeOfColor g c a :=
  Fintype.card_subtype _

namespace Test
variable (h : Test g c)
include h

omit h [Fintype C] [Fintype T] in
theorem count_at (g : Grid (Fin n) C T) (p : T → Prop) {a : Clr 2}
    (he : ∀ i, p i ↔ c i = a) :
    Fintype.card (g.Region p) = sizeOfColor g c a := by
  refine (Fintype.card_subtype (fun v => p (g.tag v))).trans ?_
  unfold sizeOfColor
  exact congrArg Finset.card (filter_congr fun _ _ => he _)

theorem single (a : Clr 2) (m : ℕ) :
    (start g c).llt (fun i => c i = a) m = constantTerm (sizeOfColor g c a) m := by
  rw [plain_subset h.orderless]
  · apply congrArg (fun z => constantTerm z m)
    exact count_at g _ (fun _ => Iff.rfl)
  exact fun e he ha hb => h.separate e he (ha.trans hb.symm)

theorem pair (a : Clr 2) (m : ℕ) :
    constantTerm (sizeOfColor g c a) m * (start g c).llt (fun i => c i ≠ a) m =
      affinePart n (opposite g c a) m := by
  have he := h.toSparse.proper _ (isolate_proper a) m
  rw [binary,opposite_eq] at he
  rw [← h.single]
  exact he

theorem pair_empty (a : Clr 2) : (start g c).llt (fun i => c i ≠ a) 0 = 0 := by
  obtain ⟨b,hb⟩ := other a
  obtain ⟨i,hi⟩ := card_pos.mp (h.occurs b)
  have hi' := (mem_filter.mp hi).2
  have : Nonempty (g.Region (fun j => c j ≠ a)) := ⟨i,fun he => hb (hi'.symm.trans he)⟩
  unfold Grid.Setting.llt enumerate
  exact sum_eq_zero fun u _ => (u (Classical.choice this)).elim0

omit h in
theorem all_empty (g : Grid (Fin n) C T) (c : T → Clr 2) (m : ℕ) :
    (start g c).llt (fun _ => False) m = 1 := by
  have : IsEmpty (g.Region (fun _ => False)) := ⟨fun z => z.property⟩
  have ht (w : g.Region (fun _ => False) → Fin m) : (start g c).term w = 1 := by
    have hw : g.legal w := ⟨fun i => isEmptyElim i,fun i => isEmptyElim i⟩
    have hl : (start g c).count w = 0 := sum_eq_zero fun z _ => z.val.1.property.elim
    rw [Grid.Setting.term,ite_eq_left hw,hl,pow_zero]
  have hv (p : T → Prop) (he : IsEmpty (g.Region p))
      (hw : ∀ w : g.Region p → Fin m, (start g c).term w = 1) :
      (start g c).llt p m = 1 := empty_value _ hw
  exact hv _ this ht

theorem double {C' T' : Type} [LinearOrder C'] [LinearOrder T'] [Fintype C'] [Fintype T']
    {g' : Grid (Fin n) C' T'} {c' : T' → Clr 2} (h' : Test g' c') (a : Clr 2)
    (hs : sizeOfColor g c a = sizeOfColor g' c' a) (ho : opposite g c a = opposite g' c' a)
    (m : ℕ) :
    (start g c).llt (fun i => c i ≠ a) m = (start g' c').llt (fun i => c' i ≠ a) m := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [h.pair_empty,h'.pair_empty]
  have hn : constantTerm (sizeOfColor g c a) m ≠ 0 := pow_ne_zero _ (first_nonzero hm)
  apply mul_left_cancel₀ hn
  rw [h.pair,hs,ho,h'.pair]

end Test
end Four

end Collisions

end
end CommutingLifts
