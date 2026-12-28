module
public import CommutingLifts.CommonGraphsDeck

/-!
# Three independent centres and the deletion test on their neighbourhoods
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

structure Three (G : Net V) (s : Finset V) (a b c : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  basis : G.Basis s {a,b,c}

namespace Deck
variable {a b c d e : V}

theorem attached (h : G.Deck s) (p : G.Five s a b c d e)
    (q : G.Link s u a) (hu : u ∉ ({a,b,c,d,e} : Finset V)) : False := by
  have hx := hu
  simp at hx
  have r := h.after q
  have hb := p.bc.avoid (Ne.symm hx.2.1) p.ab.ne.symm (Ne.symm hx.2.2.1) p.ac.symm
  have hc := p.cd.avoid (Ne.symm hx.2.2.1) p.ac.symm (Ne.symm hx.2.2.2.1) p.da
  have hd := p.de.avoid (Ne.symm hx.2.2.2.1) p.da (Ne.symm hx.2.2.2.2) p.ea.ne
  rcases r.path hb hc hd p.bd p.ce with e|e
  · obtain ⟨v,hv,hm,hn⟩ := (r.every e).extra
      (G.mem_nb.mpr ⟨hb.right,hb.edge⟩) (G.mem_nb.mpr ⟨hc.left,hc.symm.edge⟩)
    have hl := (in_drop.mp (G.mem_nb.mp hm).1).1
    exact h.conflict p q hu ⟨hl,p.ab.right,G.flip (G.mem_nb.mp hm).2⟩
      ⟨hl,p.cd.right,G.flip (G.mem_nb.mp hn).2⟩ hv
  obtain ⟨v,hv,hm,hn⟩ := (r.every e).extra
    (G.mem_nb.mpr ⟨hc.right,hc.edge⟩) (G.mem_nb.mpr ⟨hd.left,hd.symm.edge⟩)
  have hl := (in_drop.mp (G.mem_nb.mp hm).1).1
  exact h.conflict p.reverse q (by simp at hu ⊢; tauto)
    ⟨hl,p.de.right,G.flip (G.mem_nb.mp hn).2⟩
    ⟨hl,p.bc.right,G.flip (G.mem_nb.mp hm).2⟩ hv

theorem no_five (h : G.Deck s) (p : G.Five s a b c d e) : False := by
  have hall : ∀ ⦃x y⦄, G.Link s x y → x ∈ ({a,b,c,d,e} : Finset V) := by
    intro x y xy
    by_contra hx
    have hy := h.outside p xy hx
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact h.attached p xy hx
    · exact h.attached p.rotate xy (by simp at hx ⊢;tauto)
    · exact h.attached p.rotate.rotate xy (by simp at hx ⊢;tauto)
    · exact h.attached p.rotate.rotate.rotate xy (by simp at hx ⊢;tauto)
    exact h.attached p.rotate.rotate.rotate.rotate xy (by simp at hx ⊢;tauto)
  have := h.rank.vertices hall
  rw [p.vertices] at this
  omega

theorem centres (h : G.Deck s) : ∃ a b c, G.Three s a b c := by
  rcases h.rank.cover_or_ring h.triangle with ⟨t,hc,ht⟩|⟨n,f,p,hn,hk⟩
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
    exact ⟨a,b,c,hab,hac,hbc,ht⟩
  have := p.odd
  have : n = 5 ∨ n = 7 := by omega
  rcases this with rfl|rfl
  · exact (h.no_five p.five).elim
  exact (h.no_seven p).elim

end Deck

variable {a b c : V}

namespace Three
theorem rotate (p : G.Three s a b c) : G.Three s b c a :=
  ⟨p.bc,p.ab.symm,p.ac.symm,by
    rw [show ({b,c,a} : Finset V) = {a,b,c} by ext; simp; tauto]
    exact p.basis⟩

theorem flip (p : G.Three s a b c) : G.Three s b a c :=
  ⟨p.ab.symm,p.bc,p.ac,by rw [insert_comm b a];exact p.basis⟩

theorem count (p : G.Three s a b c) :
    G.size s = G.degree s a + (G.degree s b + G.degree s c) := by
  rw [p.basis.count,sum_insert (by simp [p.ab,p.ac]),sum_pair p.bc]

theorem left (p : G.Three s a b c) : a ∈ s := p.basis.sub (by simp)
theorem active (p : G.Three s a b c) (r : G.Rank s 3) : 0 < (G.nb s a).card :=
  p.basis.active (by simpa [p.ab,p.ac,p.bc] using r) (by simp)

theorem removed (p : G.Three s a b c) (e : G.Link s a v) :
    G.Two (drop s a v) b c := by
  have := p.basis.without (u:=a) (by simp) e
  rw [erase_insert (by simp [p.ab,p.ac])] at this
  exact ⟨p.bc,this⟩

theorem test (p : G.Three s a b c) (h : G.Deck s) (hv : v ∈ G.nb s a) :
    Allowed ((G.nb s b).erase v) ((G.nb s c).erase v) := by
  have e : G.Link s a v := ⟨p.left,(G.mem_nb.mp hv).1,(G.mem_nb.mp hv).2⟩
  have hb := (h.after e).every (p.removed e)
  rwa [nb_remove_centre p.basis (u:=a) (w:=b) (by simp) (by simp),
    nb_remove_centre p.basis (u:=a) (w:=c) (by simp) (by simp)] at hb

end Three

end Net

end CommonGraphs

end
end CommutingLifts
