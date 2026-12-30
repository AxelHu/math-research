module
public import CommutingLifts.ForestDescent
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# All finite forests lift in characteristic two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix

namespace Network

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V)

abbrev OrderedEdge := {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}

def src (i : OrderedEdge G) := i.val.1
def dst (i : OrderedEdge G) := i.val.2

theorem acyclic_cuts (hg : G.IsAcyclic) : Cuts (src G) (dst G) := by
  intro i
  let H := G.deleteEdges {s(src G i,dst G i)}
  refine ⟨{v | H.Reachable (src G i) v},SimpleGraph.Reachable.refl _,?_,?_⟩
  · exact SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hg i.property.2)
  · intro j hj
    have he : H.Adj (src G j) (dst G j) := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨j.property.2,?_⟩
      intro h
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h) with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact hj (Subtype.ext (Prod.ext ha hb))
      · have hx : src G j < dst G j := j.property.1
        rw [ha,hb] at hx
        exact (lt_asymm i.property.1 hx)
    exact ⟨fun h => h.trans he.reachable, fun h => h.trans he.symm.reachable⟩

theorem ordered_iff {R I : Type*} [CommRing R] [Fintype I] (A : V → Matrix I I R) :
    Compatible (src G) (dst G) A ↔ ∀ v w, G.Adj v w → Commute (A v) (A w) := by
  constructor
  · intro h v w he
    rcases he.ne.lt_or_gt with hl|hl
    · exact h ⟨(v,w),hl,he⟩
    · exact (h ⟨(w,v),hl,he.symm⟩).symm
  · exact fun h i => h _ _ i.property.2

end Network

open Network

/-- Over a field of characteristic two, every finite matrix family indexed
by a forest lifts through every square-zero thickening, with all required
edge commutations intact. -/
theorem lift_forest {V I R K : Type*} [Fintype V] [Fintype I]
    [CommRing R] [Field K] [CharP K 2] {f : R →+* K} (hf : Thickening f)
    {G : SimpleGraph V} (hg : G.IsAcyclic) (A : V → Matrix I I K)
    (h : ∀ v w, G.Adj v w → Commute (A v) (A w)) :
    ∃ B : V → Matrix I I R, (∀ v, (B v).map f = A v) ∧
      ∀ v w, G.Adj v w → Commute (B v) (B w) := by
  classical
  let orderV := LinearOrder.lift' _ (Fintype.equivFin V).injective
  obtain ⟨B,hb,hc⟩ := lift_cuts hf (acyclic_cuts G hg) ((ordered_iff G A).mpr h)
  exact ⟨B,hb,(ordered_iff G B).mp hc⟩

end
end CommutingLifts
