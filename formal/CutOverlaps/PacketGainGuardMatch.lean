import CutOverlaps.HistoryReturns

/-! Full fiberwise matchings. The two sides may have different
numbers of points, but each point has the same weight. -/

noncomputable section
open AnalyticOverlaps.Guard Finset
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {X I : Type} {A B : X → Prop} {p : X → I} {f : PartialEquiv X X}

structure Full (p : X → I) (A B : X → Prop) (f : PartialEquiv X X) : Prop where
  valid : ∀ x ∈ f.source, A x ∧ B (f x) ∧ p (f x) = p x
  saturated : ∀ x, A x → x ∉ f.source → ∀ y, B y → p y = p x → y ∈ f.target

theorem Full.flip (h : Full p A B f) : Full p B A f.symm := by
  constructor
  · intro y hy
    have ok := h.valid _ (f.map_target hy)
    rw [f.right_inv hy] at ok
    exact ⟨ok.2.1,ok.1,ok.2.2.symm⟩
  intro y hy miss x hx eq
  by_contra no
  exact miss (h.saturated x hx no y hy eq.symm)

theorem choose_full [Fintype X] [Nonempty X] (p : X → I) (A B : X → Prop) :
    ∃ f : PartialEquiv X X, Full p A B f := by
  let Good (a : Finset X × (X → X)) :=
    Set.InjOn a.2 ↑a.1 ∧ ∀ x ∈ a.1, A x ∧ B (a.2 x) ∧ p (a.2 x) = p x
  let C := univ.filter Good
  have ne : C.Nonempty := ⟨(∅,id),by simp [C,Good]⟩
  obtain ⟨⟨s,g⟩,ok,high⟩ := exists_max_image C (fun a => a.1.card) ne
  obtain ⟨inj,valid⟩ := (mem_filter.mp ok).2
  change Set.InjOn g (↑s : Set X) at inj
  refine ⟨inj.toPartialEquiv g _,valid,?_⟩
  intro x hx miss y hy eq
  by_contra no
  change y ∉ g '' (↑s : Set X) at no
  change x ∉ s at miss
  let h (a : X) := if a = x then y else g a
  have h₁ : h x = y := if_pos rfl
  have h₂ (a : X) (ha : a ∈ s) : h a = g a :=
    if_neg (by rintro rfl; exact miss ha)
  have mem : (insert x s,h) ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · change Set.InjOn h (↑(insert x s) : Set X)
      rw [coe_insert, Set.injOn_insert (show x ∉ (↑s : Set X) from miss)]
      refine ⟨fun i hi j hj e => inj hi hj ((h₂ i hi).symm.trans (e.trans (h₂ j hj))),?_⟩
      rintro ⟨i,hi,e⟩
      exact no ⟨i,hi,(h₂ i hi).symm.trans (e.trans h₁)⟩
    intro a ha
    change A a ∧ B (h a) ∧ p (h a) = p a
    rcases mem_insert.mp ha with rfl | ha
    · rw [h₁]
      exact ⟨hx,hy,eq⟩
    rw [h₂ a ha]
    exact valid a ha
  have lim : (insert x s).card ≤ s.card := high _ mem
  rw [card_insert_of_notMem miss] at lim
  omega

end DistinctPressure.PacketGain.Guarding
