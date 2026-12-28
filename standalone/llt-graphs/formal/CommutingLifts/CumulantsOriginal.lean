module
public import CommutingLifts.CumulantsPivot

/-!
# The unsplit attack statistic and its actual simultaneous minimum
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid
open ColorTable

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T] (g : Grid V C T)

open Equiv Finset MvPolynomial
open scoped Classical

variable {L K : Type*} [CommRing K] (A : Stock V L)

variable [Fintype V] [Fintype C]

variable [LinearOrder L]

/-- The original attacks. This definition makes no reference to the
offset order of individual columns or to the auxiliary internal graph. -/
def original (t : Pairs T) (u v : V) :=
  (g.tag u = t.val.1 ∧ g.tag v = t.val.2 ∧ g.ct u = g.ct v) ∨
  (g.tag v = t.val.1 ∧ g.tag u = t.val.2 ∧ g.ct v = g.ct u + 1)

def attacks (w : V → L) (t : Pairs T) :=
  #{e : V × V | g.original t e.1 e.2 ∧ w e.2 < w e.1}

omit [Fintype V] [Fintype C] in
theorem equivalent {u v : V} {t : Pairs T} :
    g.original t u v ↔ ∃ p, g.Step p u v ∧ g.matchesPair p t := by
  constructor
  · rintro (⟨a,b,h⟩|⟨a,b,h⟩)
    · have hl : g.col u < g.col v :=
        lt_of_not_ge fun he => t.property.not_ge (b ▸ a ▸ g.sorted he)
      exact ⟨⟨(g.col u,g.col v),hl⟩,
        ⟨.inl ⟨hl,h⟩,.inl rfl,.inr rfl⟩, Prod.ext a b⟩
    · have hl : g.col v < g.col u :=
        lt_of_not_ge fun he => t.property.not_ge (b ▸ a ▸ g.sorted he)
      exact ⟨⟨(g.col v,g.col u),hl⟩,
        ⟨.inr ⟨hl,h⟩,.inr rfl,.inl rfl⟩,Prod.ext a b⟩
  · rintro ⟨p,h,he⟩
    have a : g.diag p.val.1 = t.val.1 := congrArg Prod.fst he
    have b : g.diag p.val.2 = t.val.2 := congrArg Prod.snd he
    unfold original tag
    rcases g.options h with ⟨i,j,c⟩|⟨i,j,c⟩ <;> rw [i,j,a,b] <;> simp [c]

omit [Fintype V] in
theorem hit_sum (w : V → L) (t : Pairs T) (e : V × V) :
    (∑ p : Pairs C, if g.matchesPair p t ∧ g.Step p e.1 e.2 ∧ w e.2 < w e.1
        then 1 else 0) =
      if g.original t e.1 e.2 ∧ w e.2 < w e.1 then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨p,hp,hm⟩ := g.equivalent.mp h.1
    obtain ⟨q,_,hq⟩ := g.pair_unique hp.1
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · exact ite_eq_left ⟨hm,hp,h.2⟩
    intro j _ hn
    exact ite_eq_right fun k => hn ((hq _ k.2.1).trans (hq p hp).symm)
  · rename_i h
    exact Finset.sum_eq_zero fun p _ => ite_eq_right
      fun k => h ⟨g.equivalent.mpr ⟨p,k.2.1,k.1⟩,k.2.2⟩

theorem inv_eq (w : V → L) (t : Pairs T) : g.inv w t = g.attacks w t := by
  unfold inv join attacks
  rw [Finset.card_filter]
  simp_rw [← g.hit_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : g.matchesPair p t
  · simp only [h,ite_true,true_and,score,Hits,Fintype.card_subtype,Finset.card_filter]
  · simp [h]

theorem true_minimum (t : Pairs T) :
    IsLeast {n | ∃ w : V → ℕ, g.Valid w ∧ g.attacks w t = n} (g.minimum t) := by
  refine ⟨⟨g.level,g.canonical,(g.inv_eq g.level t).symm⟩,?_⟩
  rintro _ ⟨w,h,rfl⟩
  rw [← g.inv_eq]
  exact g.lower h.vert _

end Grid

end Cumulants

end
end CommutingLifts
