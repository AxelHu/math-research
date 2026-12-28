module
public import CommutingLifts.CollisionsColorTests

/-!
# Three-color restriction criteria in all finite alphabets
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


theorem cut_exists {π : Part 2} (hp : π ≠ ⊤) : ∃ a, π ≤ isolate a := by
  have h (a : Clr 2) (he : ∀ b, π a b → b = a) : π ≤ isolate a := by
    intro x y hxy
    apply isolate_iff.mpr
    exact ⟨fun hx => he _ (hx ▸ hxy),fun hy => he _ (hy ▸ π.symm hxy)⟩
  by_cases hab : π A B
  · refine ⟨D,h D ?_⟩
    intro b hb
    rcases cases_three b with rfl|rfl|rfl
    · exact (hp (eq_top_of_three hab (π.symm hb))).elim
    · exact (hp (eq_top_of_three hab (π.trans hab (π.symm hb)))).elim
    rfl
  by_cases had : π A D
  · refine ⟨B,h B ?_⟩
    intro b hb
    rcases cases_three b with rfl|rfl|rfl
    · exact (hab (π.symm hb)).elim
    · rfl
    exact (hab (π.trans had (π.symm hb))).elim
  refine ⟨A,h A ?_⟩
  intro b hb
  rcases cases_three b with rfl|rfl|rfl
  · rfl
  · exact (hab hb).elim
  exact (had hb).elim

variable {g : Grid (Fin n) C T} {c : T → Clr 2}

omit [Fintype C] [Fintype T] in
theorem sparse_of (hg : Free g) (hn : n = 3 ∨ n = 4) (ho : ∀ a, opposite g c a ≤ 1) :
    Sparse g c := by
  refine ⟨hg,hn,fun π hp => ?_⟩
  obtain ⟨a,ha⟩ := cut_exists hp
  refine le_trans (card_le_card ?_) ((opposite_eq a).trans_le (ho a))
  exact fun e he => mem_filter.mpr ⟨(mem_filter.mp he).1,ha (mem_filter.mp he).2⟩

/-- Agreement on each individual color and each pair of colors. -/
def agrees (g h : Grid (Fin n) C T) (c : T → Clr 2) :=
  ∀ (p : Clr 2 → Prop), (¬∀ a, p a) → ∀ m,
    (start g c).llt (p ∘ c) m = (start h c).llt (p ∘ c) m

theorem small_sets (p : Clr 2 → Prop) (hp : ¬∀ a, p a) :
    p = (fun _ => False) ∨ (∃ a, p = (· = a)) ∨ (∃ a, p = (· ≠ a)) := by
  have hab : A ≠ B := by decide
  have had : A ≠ D := by decide
  have hbd : B ≠ D := by decide
  have ext (q : Clr 2 → Prop) (ha : p A ↔ q A) (hb : p B ↔ q B) (hd : p D ↔ q D) :
      p = q := by
    funext a
    apply propext
    rcases cases_three a with rfl|rfl|rfl <;> assumption
  by_cases ha : p A <;> by_cases hb : p B <;> by_cases hd : p D
  · exact (hp fun a => by rcases cases_three a with rfl|rfl|rfl <;> assumption).elim
  · exact Or.inr (Or.inr ⟨D,ext _ (iff_of_true ha had) (iff_of_true hb hbd) (by simp [hd])⟩)
  · exact Or.inr (Or.inr ⟨B,ext _ (iff_of_true ha hab) (by simp [hb]) (iff_of_true hd hbd.symm)⟩)
  · exact Or.inr (Or.inl ⟨A,ext _ (iff_of_true ha rfl) (iff_of_false hb hab.symm)
      (iff_of_false hd had.symm)⟩)
  · exact Or.inr (Or.inr ⟨A,ext _ (by simp [ha]) (iff_of_true hb hab.symm)
      (iff_of_true hd had.symm)⟩)
  · exact Or.inr (Or.inl ⟨B,ext _ (iff_of_false ha hab) (iff_of_true hb rfl)
      (iff_of_false hd hbd.symm)⟩)
  · exact Or.inr (Or.inl ⟨D,ext _ (iff_of_false ha had) (iff_of_false hb hbd)
      (iff_of_true hd rfl)⟩)
  exact Or.inl (ext _ (iff_false_intro ha) (iff_false_intro hb) (iff_false_intro hd))

theorem Test.agree {h : Grid (Fin n) C T} (hg : Test g c) (hh : Test h c)
    (hs : sizeOfColor g c = sizeOfColor h c) (ho : opposite g c = opposite h c) :
    agrees g h c := by
  intro p hp m
  rcases small_sets p hp with rfl|⟨a,rfl⟩|⟨a,rfl⟩
  · exact (all_empty _ _ m).trans (all_empty _ _ m).symm
  · exact (hg.single a m).trans (by rw [hs]; exact (hh.single a m).symm)
  exact hg.double hh a (congrFun hs a) (congrFun ho a) m

end Four

end Collisions

end
end CommutingLifts
