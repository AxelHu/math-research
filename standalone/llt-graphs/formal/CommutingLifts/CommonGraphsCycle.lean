module
public import CommutingLifts.CommonGraphsOdd
public import CommutingLifts.CommonGraphsDelete

/-!
# The induced pentagon at matching number two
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

omit [LinearOrder V] in
theorem TriangleFree.bend {x y z : V} (h : G.TriangleFree s) (p : G.Link s x y)
    (q : G.Link s y z) : ¬G.Adj x z :=
  fun he => h p q ⟨q.right,p.left,G.flip he⟩

/-- A cycle with distinct vertices. -/
structure Five (G : Net V) (s : Finset V) (a b c d e : V) : Prop where
  ab : G.Link s a b
  bc : G.Link s b c
  cd : G.Link s c d
  de : G.Link s d e
  ea : G.Link s e a
  ac : a ≠ c
  bd : b ≠ d
  ce : c ≠ e
  da : d ≠ a
  eb : e ≠ b

variable {a b c d e : V}

omit [LinearOrder V] in
theorem OddRing.five {f : ℕ → V} (p : G.OddRing s 5 f) :
    G.Five s (f 0) (f 1) (f 2) (f 3) (f 4) :=
  ⟨p.edge 0 (by decide),p.edge 1 (by decide),p.edge 2 (by decide),p.edge 3 (by decide),
    p.closing (i:=4) rfl,p.distinct (by decide) (by decide),
    p.distinct (by decide) (by decide),p.distinct (by decide) (by decide),
    (p.distinct (by decide) (by decide)).symm,(p.distinct (by decide) (by decide)).symm⟩

namespace Five

omit [LinearOrder V] in
theorem rotate (p : G.Five s a b c d e) : G.Five s b c d e a :=
  ⟨p.bc,p.cd,p.de,p.ea,p.ab,p.bd,p.ce,p.da,p.eb,p.ac⟩

omit [LinearOrder V] in
theorem reverse (p : G.Five s a b c d e) : G.Five s a e d c b :=
  ⟨p.ea.symm,p.de.symm,p.cd.symm,p.bc.symm,p.ab.symm,
    p.da.symm,p.ce.symm,p.bd.symm,p.ac.symm,p.eb.symm⟩

theorem vertices (p : G.Five s a b c d e) :
    ({a,b,c,d,e} : Finset V).card = 5 := by
  simp [p.ab.ne,p.ac,p.da.symm,p.ea.ne.symm,p.bc.ne,p.bd,p.eb.symm,p.cd.ne,p.ce,p.de.ne]

theorem drop_first (p : G.Five s a b c d e) (h : G.Rank s 2)
    {x y : V} (q : G.Link s x y) (hx : x ∉ ({b,c,d,e} : Finset V))
    (hy : y ∉ ({b,c,d,e} : Finset V)) : False := by
  simp at hx hy
  have k : G.Link (drop s x y) b c :=
    ⟨in_drop.mpr ⟨p.bc.left,Ne.symm hx.1,Ne.symm hy.1⟩,
      in_drop.mpr ⟨p.bc.right,Ne.symm hx.2.1,Ne.symm hy.2.1⟩,p.bc.edge⟩
  have r : G.Clean (drop (drop s x y) b c) := (h.after q).after k
  exact r ⟨in_drop.mpr ⟨in_drop.mpr
    ⟨p.de.left,Ne.symm hx.2.2.1,Ne.symm hy.2.2.1⟩,p.bd.symm,p.cd.ne.symm⟩,
      in_drop.mpr ⟨in_drop.mpr
    ⟨p.de.right,Ne.symm hx.2.2.2,Ne.symm hy.2.2.2⟩,p.eb,p.ce.symm⟩,p.de.edge⟩

theorem contains (p : G.Five s a b c d e) (h : G.Rank s 2)
    {x y : V} (q : G.Link s x y) : x ∈ ({a,b,c,d,e} : Finset V) := by
  by_contra hx
  simp at hx
  by_cases ha : y = a
  · subst y
    exact p.drop_first h q (by simp_all) (by simp [p.ab.ne,p.ac,p.da.symm,p.ea.ne.symm])
  by_cases hb : y = b
  · subst y
    exact p.rotate.drop_first h q (by simp_all) (by simp [p.bc.ne,p.bd,p.eb.symm,ha])
  by_cases hc : y = c
  · subst y
    exact p.rotate.rotate.drop_first h q (by simp_all) (by simp [p.cd.ne,p.ce,ha,hb])
  by_cases hd : y = d
  · subst y
    exact p.rotate.rotate.rotate.drop_first h q (by simp_all) (by simp [p.de.ne,ha,hb,hc])
  exact p.rotate.rotate.rotate.rotate.drop_first h q (by simp_all) (by simp [ha,hb,hc,hd])

theorem neighbours (p : G.Five s a b c d e) (hr : G.Rank s 2)
    (ht : G.TriangleFree s) : G.nb s a = {b,e} := by
  ext x
  constructor
  · intro hm
    obtain ⟨hx,he⟩ := G.mem_nb.mp hm
    have hc := p.contains hr (show G.Link s x a from ⟨hx,p.ab.left,G.flip he⟩)
    simp only [mem_insert,mem_singleton] at hc ⊢
    rcases hc with rfl|rfl|rfl|rfl|rfl
    · exact (G.irrefl _ he).elim
    · exact .inl rfl
    · exact (ht.bend p.ab p.bc he).elim
    · exact (ht.bend p.ea.symm p.de.symm he).elim
    exact .inr rfl
  simp only [mem_insert,mem_singleton,mem_nb]
  rintro (rfl|rfl)
  · exact ⟨p.ab.right,p.ab.edge⟩
  exact ⟨p.ea.left,p.ea.symm.edge⟩

end Five

end Net

end CommonGraphs

end
end CommutingLifts
