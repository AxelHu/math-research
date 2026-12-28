module
public import CommutingLifts.CommonGraphsBow

/-!
# Complete pointwise classification from the two-centre deletion theorem
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} [LinearOrder V] {G : Net V}
variable {s t : Finset V} {u v w : V} {k : ℕ}

variable {a b c : V}
namespace Three

theorem large_or_listed (p : G.Three s a b c) (h : G.Deck s) :
    3 ≤ (G.nb s a).card ∨ G.Listed s := by
  by_cases ha : 3 ≤ (G.nb s a).card
  · exact .inl ha
  right
  by_cases hab : Disjoint (G.nb s a) (G.nb s b)
  · by_cases hac : Disjoint (G.nb s a) (G.nb s c)
    · exact p.alone h hab hac
    have := p.turn.large_of_joint h hac
    exact p.turn.bow h (by omega) hac
  have := p.large_of_joint h hab
  exact p.bow h (by omega) hab

theorem comparable (p : G.Three s a b c) (h : G.Deck s)
    (ha : 3 ≤ (G.nb s a).card) (hb : 3 ≤ (G.nb s b).card)
    (hc : 3 ≤ (G.nb s c).card) : G.nb s a ⊆ G.nb s b ∨ G.nb s b ⊆ G.nb s a := by
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn.1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn.2
  have he : ¬G.nb s c ⊆ {x,y} := by
    intro e
    have := card_le_card e
    have hxy : x ≠ y := fun q => hx' (q.symm ▸ hy)
    rw [card_pair hxy] at this
    omega
  obtain ⟨v,hv,hv'⟩ := not_subset.mp he
  have hvx : x ≠ v := fun q => hv' (q ▸ mem_insert_self _ _)
  have hvy : y ≠ v := fun q => hv' (q ▸ show y ∈ ({x,y} : Finset V) by simp)
  have hsub := p.rotate.rotate.test h hv
  have he' (A : Finset V) (hA : 3 ≤ A.card) : 2 ≤ (A.erase v).card := by
    rw [card_erase_eq_ite]
    split <;> omega
  rcases hsub with ⟨_,hh⟩|⟨_,_,hs|hs⟩
  · have := he' _ ha
    have := he' _ hb
    omega
  · exact hx' (mem_erase.mp (hs (mem_erase.mpr ⟨hvx,hx⟩))).2
  exact hy' (mem_erase.mp (hs (mem_erase.mpr ⟨hvy,hy⟩))).2

theorem classify (p : G.Three s a b c) (h : G.Deck s) : G.Listed s := by
  rcases p.large_or_listed h with ha|q
  case inr => exact q
  rcases p.rotate.large_or_listed h with hb|q
  case inr => exact q
  rcases p.rotate.rotate.large_or_listed h with hc|q
  case inr => exact q
  have hab := p.comparable h ha hb hc
  have hbc := p.rotate.comparable h hb hc ha
  have hca := p.rotate.rotate.comparable h hc ha hb
  rcases hab with hab|hba
  · rcases hbc with hbc|hcb
    · exact ⟨a,b,c,p,.chain ha hab hbc⟩
    rcases hca with hca|hac
    · exact ⟨c,a,b,p.rotate.rotate,.chain hc hca hab⟩
    exact ⟨a,c,b,p.turn,.chain ha hac hcb⟩
  rcases hca with hca|hac
  · rcases hbc with hbc|hcb
    · exact ⟨b,c,a,p.rotate,.chain hb hbc hca⟩
    exact ⟨c,b,a,p.rotate.flip,.chain hc hcb hba⟩
  exact ⟨b,a,c,p.flip,.chain hb hba hac⟩

end Three

/-- Every nontrivial part has either the three-star, edge plus two-centre,
star plus square, two-square, or nested three-centre description. -/
theorem Deck.listed (h : G.Deck s) : G.Listed s := by
  obtain ⟨a,b,c,p⟩ := h.centres
  exact p.classify h

end Net

end CommonGraphs

end
end CommutingLifts
