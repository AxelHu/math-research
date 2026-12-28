module
public import CommutingLifts.CommonGraphsPath

/-!
# Local deletions rule out odd cycles in the three-edge case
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

/-- Conditions inherited by a positive summand for second row three. -/
structure Deck (G : Net V) (s : Finset V) : Prop where
  rank : G.Rank s 3
  triangle : G.TriangleFree s
  after : ∀ ⦃u v⦄, G.Link s u v → G.Rigid (drop s u v)

theorem Link.avoid {x y : V} (p : G.Link s u v)
    (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y) :
    G.Link (drop s x y) u v :=
  ⟨in_drop.mpr ⟨p.left,ux,uy⟩,in_drop.mpr ⟨p.right,vx,vy⟩,p.edge⟩

namespace Deck

theorem no_seven (h : G.Deck s) {f : ℕ → V} (p : G.OddRing s 7 f) : False := by
  have ha : ∀ i, 2 ≤ i → i ≤ 5 → G.Link (drop s (f 0) (f 1)) (f i) (f (i+1)) := by
    intro i hi hi'
    exact (p.edge i (by omega)).avoid (p.distinct (by omega) (by omega)).symm
      (p.distinct (by omega) (by omega)).symm (p.distinct (by omega) (by omega)).symm
      (p.distinct (by omega) (by omega)).symm
  exact (h.after (p.edge 0 (by decide))).no_long_path
    (ha 2 (by decide) (by decide)) (ha 3 (by decide) (by decide))
    (ha 4 (by decide) (by decide)) (ha 5 (by decide) (by decide))
    (p.distinct (by decide) (by decide)) (p.distinct (by decide) (by decide))
    (p.distinct (by decide) (by decide)) (p.distinct (by decide) (by decide))
    (p.distinct (by decide) (by decide)) (p.no_chord (by decide) (by decide) (by decide))
    (p.no_chord (by decide) (by decide) (by decide))

variable {a b c d e : V}

theorem outside (h : G.Deck s) (p : G.Five s a b c d e) (q : G.Link s u v)
    (hu : u ∉ ({a,b,c,d,e} : Finset V)) :
    v ∈ ({a,b,c,d,e} : Finset V) := by
  by_contra hv
  have sub (i : V) (hi : i ∈ ({a,b,c,d,e} : Finset V)) : i ≠ u ∧ i ≠ v :=
    ⟨fun r => hu (r ▸ hi),fun r => hv (r ▸ hi)⟩
  have ha := sub a (by simp)
  have hb := sub b (by simp)
  have hc := sub c (by simp)
  have hd := sub d (by simp)
  have he := sub e (by simp)
  obtain ⟨x,y,r⟩ := (h.after q).exists_pair
  have hb' := r.basis.lossless (p.ab.avoid ha.1 ha.2 hb.1 hb.2)
  have hc' := r.basis.lossless (p.bc.avoid hb.1 hb.2 hc.1 hc.2)
  have hd' := r.basis.lossless (p.cd.avoid hc.1 hc.2 hd.1 hd.2)
  have he' := r.basis.lossless (p.de.avoid hd.1 hd.2 he.1 he.2)
  have ha' := r.basis.lossless (p.ea.avoid he.1 he.2 ha.1 ha.2)
  tauto

theorem conflict (h : G.Deck s) (p : G.Five s a b c d e) (ua : G.Link s u a)
    (hu : u ∉ ({a,b,c,d,e} : Finset V))
    (vb : G.Link s v b) (vd : G.Link s v d) (hv : v ≠ c) : False := by
  have va : v ≠ a := fun eq => h.triangle.bend p.ea.symm p.de.symm (eq ▸ vd.edge)
  have ve : v ≠ e := fun eq => h.triangle.bend p.ea p.ab (eq ▸ vb.edge)
  have hn : v ∉ ({a,b,c,d,e} : Finset V) := by
    simp [va,vb.ne,hv,vd.ne,ve]
  let t := drop s c d
  have r := h.after p.cd
  have ha : G.Link t e a := p.ea.avoid p.ce.symm p.de.ne.symm p.ac p.da.symm
  have hb : G.Link t a b := p.ab.avoid p.ac p.da.symm p.bc.ne p.bd
  have hc : G.Link t b v := vb.symm.avoid p.bc.ne p.bd hv vd.ne
  rcases r.path ha hb hc p.eb va.symm with q|q
  · have hno : ¬ u = e ∧ ¬ u = b ∧ u ≠ c ∧ u ≠ d := by simp at hu; tauto
    have q' := q.hits (ua.avoid hno.2.2.1 hno.2.2.2 p.ac p.da.symm)
    exact q'.elim hno.1 (fun q' => q'.elim hno.2.1
      (fun q' => q'.elim p.ea.ne.symm p.ab.ne))
  have hn' := ((r.every q).nested (G.mem_nb.mpr ⟨hb.right,hb.edge⟩)
    (G.mem_nb.mpr ⟨hc.left,vb.edge⟩)).2.1
  have sub : G.nb t v ⊆ {b} := by
    intro x hx
    have he' := G.mem_nb.mp hx
    have hm := in_drop.mp he'.1
    have hl := h.outside p (show G.Link s v x from ⟨vb.left,hm.1,he'.2⟩) hn
    simp only [mem_insert,mem_singleton] at hl ⊢
    rcases hl with rfl|rfl|rfl|rfl|rfl
    · exact (h.triangle.bend vb p.ab.symm he'.2).elim
    · rfl
    · exact (hm.2.1 rfl).elim
    · exact (hm.2.2 rfl).elim
    exact (h.triangle.bend vd p.de he'.2).elim
  have hh := card_le_card sub
  rw [card_singleton] at hh
  exact (show ¬2 ≤ 1 by decide) (hn'.trans hh)

end Deck

end Net

end CommonGraphs

end
end CommutingLifts
