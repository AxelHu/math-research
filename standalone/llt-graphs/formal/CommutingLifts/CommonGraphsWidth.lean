module
public import CommutingLifts.CommonGraphsDoubles
public import CommutingLifts.CommonGraphsTypes

/-!
# An observable width for graphs with an independent cover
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

/-- The number of common neighbours, with small values indistinguishable
from zero when one only tests large complete bipartite subgraphs. -/
def truncate (k r : ℕ) := if k ≤ r then r else 0

def Width (G : Net V) (s : Finset V) (k r : ℕ) : Prop :=
  r ≤ s.card ∧ (r = 0 ∨ k ≤ r) ∧
  ∀ j, k ≤ j → G.freq s (k+j) (k*j) = r.choose j

def width (G : Net V) (s : Finset V) (k : ℕ) :=
  if h : ∃ r, G.Width s k r then h.choose else 0

variable {r m : ℕ}

theorem Width.unique (p : G.Width s k r) (q : G.Width s k m) : r=m := by
  have hn {a b : ℕ} (ha : G.Width s k a) (hb : G.Width s k b) (h : a < b) : False := by
    have he : k ≤ b := by rcases hb.2.1 with e|e <;> omega
    have eq := (ha.2.2 b he).symm.trans (hb.2.2 b he)
    rw [Nat.choose_self,Nat.choose_eq_zero_of_lt h] at eq
    contradiction
  exact le_antisymm (le_of_not_gt (hn q p)) (le_of_not_gt (hn p q))

theorem Width.value (p : G.Width s k r) : G.width s k = r := by
  rw [width,dite_eq_left (show ∃ m, G.Width s k m from ⟨_,p⟩)]
  exact Width.unique (Classical.choose_spec _) p

theorem Width.read (p : G.Width s k r) : G.Width s k (G.width s k) := by
  rw [p.value]
  exact p

theorem Basis.width (p : G.Basis s t) (hc : t.card=k) :
    G.Width s k (truncate k (G.common s t).card) := by
  have hn := card_le_card (G.common_sub s t)
  unfold truncate
  split
  · refine ⟨hn,.inr ‹_›,fun j hj => ?_⟩
    subst k
    exact p.complete hj
  refine ⟨Nat.zero_le _,.inl rfl,fun j hj => ?_⟩
  subst k
  rw [p.complete hj,Nat.choose_eq_zero_of_lt (show (G.common s t).card < j by omega),
    Nat.choose_eq_zero_of_lt (show 0 < j by omega)]

theorem Two.width {a b : V} (p : G.Two s a b) :
    G.width s 2 = truncate 2 (G.nb s a ∩ G.nb s b).card := by
  rw [← common_eq]
  exact (p.basis.width (card_pair p.ne)).value

theorem Five.width {a b c d e : V} (p : G.Five s a b c d e) (hr : G.Rank s 2)
    (ht : G.TriangleFree s) : G.Width s 2 0 := by
  refine ⟨Nat.zero_le _,.inl rfl,fun j hj => ?_⟩
  rw [freq,Nat.choose_eq_zero_of_lt (show 0 < j by omega),card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro U hU
  obtain ⟨hs,hn,he⟩ := in_blocks.mp hU
  exact (p.sparse hr ht hs hj (by omega : U.card=j+2)).ne he

theorem Rank.width_two (h : G.Rank s 2) (ht : G.TriangleFree s) :
    G.Width s 2 (G.width s 2) := by
  rcases h.pair_or_five ht with ⟨a,b,p⟩|⟨a,b,c,d,e,p⟩
  · exact (p.basis.width (card_pair p.ne)).read
  exact (p.width h ht).read

theorem Three.common_eq (G : Net V) (s : Finset V) (a b c : V) :
    G.common s {a,b,c} = G.nb s a ∩ G.nb s b ∩ G.nb s c := by
  ext i
  simp
  tauto

theorem Three.width {a b c : V} (p : G.Three s a b c) :
    G.width s 3 = truncate 3 (G.nb s a ∩ G.nb s b ∩ G.nb s c).card := by
  rw [← common_eq]
  exact (p.basis.width (show ({a,b,c} : Finset V).card=3 by simp [p.ab,p.ac,p.bc])).value

theorem Deck.width_three (h : G.Deck s) : G.Width s 3 (G.width s 3) := by
  obtain ⟨a,b,c,p⟩ := h.centres
  exact (p.basis.width (show ({a,b,c} : Finset V).card=3 by simp [p.ab,p.ac,p.bc])).read

end Net

end CommonGraphs

end
end CommutingLifts
