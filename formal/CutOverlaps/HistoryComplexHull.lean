import CutOverlaps.PairOpenWords

/-! A common compact connected region strictly containing all the
image closures, including for unbounded ambient domains. -/
noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.History

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem compact_hull (op : IsOpen Δ) (conn : IsConnected Δ)
    (compact : IsCompact E) (sub : E ⊆ Δ) :
    ∃ K, IsCompact K ∧ IsConnected K ∧ K ⊆ Δ ∧ E ⊆ interior K := by
  obtain ⟨o,ho⟩ := conn.nonempty
  suffices ∃ K, IsCompact K ∧ IsPreconnected K ∧ o ∈ K ∧ K ⊆ Δ ∧ E ⊆ interior K by
    obtain ⟨K,hK,pc,mem,inside,incl⟩ := this
    exact ⟨K,hK,⟨⟨o,mem⟩,pc⟩,inside,incl⟩
  refine compact.induction_on ?_ ?_ ?_ ?_
  · exact ⟨{o},isCompact_singleton,isPreconnected_singleton,mem_singleton o,
      singleton_subset_iff.mpr ho,empty_subset _⟩
  · rintro s t st ⟨K,hK,pc,mem,inside,incl⟩
    exact ⟨K,hK,pc,mem,inside,st.trans incl⟩
  · rintro s t ⟨K,hK,pc,mem,inside,incl⟩ ⟨U,hU,pc',mem',inside',incl'⟩
    exact ⟨K ∪ U,hK.union hU,IsPreconnected.union o mem mem' pc pc',Or.inl mem,
      union_subset inside inside',union_subset (incl.trans (interior_mono subset_union_left))
      (incl'.trans (interior_mono subset_union_right))⟩
  intro x hx
  obtain ⟨p,hp⟩ := (op.isConnected_iff_isPathConnected.mp conn).joinedIn o ho x (sub hx)
  obtain ⟨r,hr,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (sub hx))
  refine ⟨Metric.ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),
    range p ∪ closedBall x r,(isCompact_range p.continuous).union (isCompact_closedBall _ _),
    IsPreconnected.union x ⟨1,p.target⟩ (mem_closedBall_self hr.le)
      (isPreconnected_range p.continuous) (convex_closedBall _ _).isPreconnected,
    Or.inl ⟨0,p.source⟩,union_subset (range_subset_iff.mpr hp) ball,
    interior_maximal (ball_subset_closedBall.trans subset_union_right) isOpen_ball⟩

theorem trapping_hull [Finite A] (family : OpenFamily Δ φ) :
    ∃ K, IsCompact K ∧ IsConnected K ∧ K ⊆ Δ ∧
      ∀ i, closure (φ i '' Δ) ⊆ interior K := by
  obtain ⟨K,comp,conn,inside,hull⟩ := compact_hull family.op family.conn
    (isCompact_iUnion family.compact) (iUnion_subset fun i => (family.letter i).inner)
  exact ⟨K,comp,conn,inside,fun i => (subset_iUnion _ i).trans hull⟩

theorem bounded_restriction [Finite A] (family : OpenFamily Δ φ) :
    ∃ U, Family U φ ∧ U ⊆ Δ ∧ ∀ i, MapsTo (φ i) Δ U := by
  obtain ⟨K,comp,conn,inside,hull⟩ := trapping_hull family
  obtain ⟨x,hx⟩ := conn.nonempty
  obtain ⟨r,hr,room⟩ := comp.exists_cthickening_subset_open family.op inside
  let U := connectedComponentIn (thickening r K) x
  have near : U ⊆ thickening r K := connectedComponentIn_subset _ _
  have sub := near.trans ((thickening_subset_cthickening _ _).trans room)
  have inU : K ⊆ U := conn.isPreconnected.subset_connectedComponentIn hx
    (self_subset_thickening hr _)
  have capture (i : A) : closure (φ i '' Δ) ⊆ U := (hull i).trans (interior_subset.trans inU)
  have maps (i : A) : MapsTo (φ i) Δ U := fun _ hz =>
    capture i (subset_closure (mem_image_of_mem _ hz))
  refine ⟨U,⟨⟨isOpen_thickening.connectedComponentIn,
    ⟨⟨x,inU hx⟩,isPreconnected_connectedComponentIn⟩,
    comp.isBounded.thickening.subset near⟩,?_,fun p hp => family.moves p (sub hp)⟩,sub,maps⟩
  exact fun i => ⟨(maps i).mono_left sub,(family.letter i).inj.mono sub,
    (family.letter i).hol.mono sub,(closure_mono (image_mono sub)).trans (capture i)⟩

end CutOverlaps.History
