import OrbitImages.Flags.Vertices
import OrbitImages.Flags.Equality
import OrbitImages.Flags.Sharp

/-! With one vertex at the target rank, both bracket endpoints
are that vertex. Otherwise they are consecutive vertices. -/

namespace OrbitFlags

variable {L : Type*} [Lattice L] {ι : Type*} {r : Rank L}
    {s : Sym r ι} {v a b : L} {t k : ℝ}

structure Bracket (s : Sym r ι) (v : L) (k : ℝ) (a b : L) : Prop extends Across s k a b where
  va : Vertex s v a
  vb : Vertex s v b
  below : ∀ x, Vertex s v x → r.dim x ≤ k → x ≤ a
  above : ∀ x, Vertex s v x → k ≤ r.dim x → b ≤ x

theorem vertex_le {x y : L} (hx : Vertex s v x) (hy : Vertex s v y)
    (he : r.dim x ≤ r.dim y) : x ≤ y := by
  rcases comparable hx hy with h|h
  · exact h
  · rcases h.eq_or_lt with h'|h'
    · exact h'.ge
    · exact ((r.increase h').not_ge he).elim

theorem Bracket.unique {c e : L} (h : Bracket s v k a b) (h' : Bracket s v k c e) :
    a = c ∧ b = e :=
  ⟨le_antisymm (h'.below _ h.va h.low) (h.below _ h'.va h'.low),
   le_antisymm (h.above _ h'.vb h'.high) (h'.above _ h.vb h.high)⟩

theorem one_vertex (h : Vertex s v a) (he : r.dim a = k) : Bracket s v k a a := by
  have hf : s.Fixed a := by obtain ⟨_,ha,_⟩ := h; exact ha.fixed
  exact ⟨⟨hf,hf,le_rfl,he.le,he.ge⟩,h,h,fun _ hx hle => vertex_le hx h (hle.trans_eq he.symm),
    fun _ hx hge => vertex_le h hx (he.trans_le hge)⟩

theorem Ends.bracket (h : Ends s v t a b) (ha : r.dim a ≤ k) (hb : k ≤ r.dim b) :
    ∃ x y, Bracket s v k x y ∧ Best s v t x ∧ Best s v t y := by
  obtain ⟨va,vb,hc⟩ := h.adjacent
  rcases ha.eq_or_lt with h1|h1
  · exact ⟨a,a,one_vertex va h1,h.low,h.low⟩
  rcases hb.eq_or_lt with h2|h2
  · exact ⟨b,b,one_vertex vb h2.symm,h.high,h.high⟩
  refine ⟨a,b,⟨⟨h.low.fixed,h.high.fixed,h.least _ h.high,ha,hb⟩,va,vb,?_,?_⟩,h.low,h.high⟩
  · intro x hx hxk
    exact (hc _ hx).resolve_right fun hbx => h2.not_ge ((r.mono hbx).trans hxk)
  · intro x hx hkx
    exact (hc _ hx).resolve_left fun hxa => h1.not_ge (hkx.trans (r.mono hxa))

end OrbitFlags
