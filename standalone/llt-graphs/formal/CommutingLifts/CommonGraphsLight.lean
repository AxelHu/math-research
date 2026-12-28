module
public import CommutingLifts.CommonGraphsStars

/-!
# Bounding the marked-edge count by deletion statistics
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
/-- Neither a three-edge nor a four-edge graph. These bounds handle
the four non-star patterns together. -/
structure Heavy (G : Net V) (s : Finset V) : Prop where
  size : 5 ≤ G.size s
  vertices : G.removed s 2 = 0
  edges : G.marked s 2 ≤ 2 * G.removed s 3

namespace Three
variable (p : G.Three s a b c)
include p

theorem share (hs : Disjoint (G.nb s a) (G.nb s b))
    (hb : (G.nb s b).card = 1) (hc : 2 ≤ (G.nb s c).card) :
    G.contribution s a ((G.nb s b).card + (G.nb s c).card) ≤
      2 * hit ((G.nb s b).card + (G.nb s c).card) 3 := by
  rw [contribution,sum_boole,Nat.cast_id,hb]
  have he (x : V) (hx : x ∈ G.nb s a) (heq : 1 + G.degree s x = 1 + (G.nb s c).card) :
      x ∈ G.nb s c ∧ (G.nb s c).card = 2 := by
    rw [p.among hx,ite_eq_right (Finset.disjoint_left.mp hs hx)] at heq
    split at heq <;> constructor <;> first | assumption | omega
  by_cases hv : (G.nb s c).card = 2
  · rw [hv,hit,ite_eq_left (by decide : 1+2 = (3:ℕ)),mul_one]
    apply le_trans _ hv.le
    apply card_le_card
    intro x hx
    exact (he x (mem_filter.mp hx).1 (by rw [hv];exact (mem_filter.mp hx).2)).1
  have ht : (G.nb s a).filter (fun x => 1+G.degree s x=1+(G.nb s c).card) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx =>
      hv (he x (mem_filter.mp hx).1 (mem_filter.mp hx).2).2
  rw [ht,card_empty]
  exact Nat.zero_le _

theorem heavy_pair (ha : (G.nb s a).card = 1) (hb : 2 ≤ (G.nb s b).card)
    (hbc : G.nb s b ⊆ G.nb s c) (hac : Disjoint (G.nb s a) (G.nb s c)) : G.Heavy s := by
  have hc := card_le_card hbc
  have hab := hac.mono_right hbc
  have hm := p.count'
  refine ⟨by omega,?_,?_⟩
  · exact p.leaf_bound 2 (fun _ h hu => p.no_common h hu hab)
      (by omega) (by omega) (by omega) (by omega)
  have hr := p.lower 3
  have h₁ := p.flip.share hab.symm ha (by omega)
  have h₂ := p.rotate.rotate.share hac.symm ha hb
  rw [p.marked_eq,p.cheap (by omega) hab,add_comm (G.nb s c).card (G.nb s a).card]
  rw [fromRoots] at hr
  omega

theorem big_share {d : ℕ} (h : ∀ x ∈ s, x ∉ ({a,b,c} : Finset V) → G.degree s x ≤ 2)
    (hd : 4 ≤ d) : G.contribution s a d = 0 := by
  refine sum_eq_zero fun x hx => ite_eq_right ?_
  have := h x (G.nb_sub hx) (p.outside hx)
  omega

theorem heavy_split (ha : 2 ≤ (G.nb s a).card) (hb : 2 ≤ (G.nb s b).card)
    (hc : 2 ≤ (G.nb s c).card) (hab : Disjoint (G.nb s a) (G.nb s b)) : G.Heavy s := by
  have hm := p.count'
  refine ⟨by omega,?_,?_⟩
  · exact p.leaf_bound 3 (fun _ => p.low) (by omega) (by omega) (by omega) (by omega)
  have h (x : V) (hx : x ∈ s) (hu : x ∉ ({c,a,b} : Finset V)) : G.degree s x ≤ 2 := by
    rw [show ({c,a,b} : Finset V) = {a,b,c} by ext; simp; tauto] at hu
    exact p.no_common hx hu hab
  rw [p.marked_eq,p.cheap (by omega) hab,p.flip.cheap (by omega) hab.symm,
    p.rotate.rotate.big_share h (by omega)]
  exact Nat.zero_le _

theorem heavy_nested (ha : 3 ≤ (G.nb s a).card)
    (hab : G.nb s a ⊆ G.nb s b) (hbc : G.nb s b ⊆ G.nb s c) : G.Heavy s := by
  have hb := card_le_card hab
  have hc := card_le_card hbc
  have hm := p.count'
  refine ⟨by omega,?_,?_⟩
  · exact p.leaf_bound 3 (fun _ => p.low) (by omega) (by omega) (by omega) (by omega)
  rw [p.marked_eq,p.expensive (by omega),p.rotate.expensive (by omega),
    p.rotate.rotate.expensive (by omega)]
  exact Nat.zero_le _

end Three

end Net

end CommonGraphs

end
end CommutingLifts
