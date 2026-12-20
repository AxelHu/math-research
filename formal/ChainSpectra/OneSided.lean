import ChainSpectra.Perfect

/-! In the strictly decreasing case, infinite members correspond
exactly to limits from above. This includes infinite optima. -/

open Set Topology
namespace ChainSpectra

variable {I Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {K H : Set (Set I)} {s : Set I} {f : Set I → Y} {y : Y}

theorem closure_image (hc : IsClosed K) (hf : ContinuousOn f K) (hs : H ⊆ K) :
    closure (f '' H) = f '' closure H := by
  have h := hf.mono (closure_minimal hs hc)
  apply Subset.antisymm
  · exact closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn h).isClosed
  · exact h.image_closure

theorem finite_spectrum (hk : Hereditary K) (hc : IsClosed K)
    (hf : ContinuousOn f K) :
    closure (f '' {t ∈ K | t.Finite}) = f '' K := by
  have h : {t ∈ K | t.Finite} ⊆ K := fun _ ht => ht.1
  have e := Subset.antisymm (closure_minimal h hc) (fun _ ht => finite_dense hk ht)
  rw [closure_image hc hf h,e]

variable [PartialOrder Y]

def fromAbove (y : Y) (E : Set Y) : Prop := y ∈ closure {z ∈ E | y < z}

theorem above_infinite (hc : IsClosed K) (hf : ContinuousOn f K)
    (ha : StrictAntiOn f K) (hy : fromAbove y (f '' K)) :
    ∃ t ∈ K, t.Infinite ∧ f t = y := by
  let H := {t ∈ K | y < f t}
  have hs : H ⊆ K := fun _ ht => ht.1
  have hm : y ∈ closure (f '' H) := by
    refine closure_mono ?_ hy
    rintro _ ⟨⟨t,ht,rfl⟩,hy'⟩
    exact ⟨t,⟨ht,hy'⟩,rfl⟩
  rw [closure_image hc hf hs] at hm
  obtain ⟨t,ht,he⟩ := hm
  have htK := closure_minimal hs hc ht
  refine ⟨t,htK,?_,he⟩
  intro hfin
  obtain ⟨s,ha',hs',hlt⟩ := mem_closure_iff_nhds.mp ht _ (agrees_nhds t hfin)
  have hts : t ⊆ s := fun i hi => (ha' i hi).mp hi
  exact hlt.not_ge ((ha.antitoneOn htK hs' hts).trans_eq he)

omit [T2Space Y] in
theorem infinite_above_finite (hk : Hereditary K) (hf : ContinuousOn f K)
    (ha : StrictAntiOn f K) (hs : s ∈ K) (hi : s.Infinite) :
    fromAbove (f s) (f '' {t ∈ K | t.Finite}) := by
  let H := {t : Set I | t ⊆ s ∧ t.Finite}
  have ht : H ⊆ K := fun _ h => hk hs h.1
  have hm : s ∈ closure H :=
    finite_dense (K := 𝒫 s) (fun _ _ h hsub => hsub.trans h) Subset.rfl
  refine closure_mono ?_ (((hf s hs).mono ht).mem_closure_image hm)
  rintro _ ⟨t,h,rfl⟩
  exact ⟨⟨t,⟨ht h,h.2⟩,rfl⟩,ha (ht h) hs ⟨h.1,fun he => hi (h.2.subset he)⟩⟩

omit [T2Space Y] in
theorem fromAbove.mono {E F : Set Y} (h : fromAbove y E) (hs : E ⊆ F) :
    fromAbove y F := by
  unfold fromAbove at h ⊢
  refine closure_mono ?_ h
  exact fun _ ht => ⟨hs ht.1,ht.2⟩

theorem above_iff (hk : Hereditary K) (hc : IsClosed K) (hf : ContinuousOn f K)
    (ha : StrictAntiOn f K) :
    fromAbove y (f '' K) ↔ ∃ t ∈ K, t.Infinite ∧ f t = y := by
  refine ⟨above_infinite hc hf ha,?_⟩
  rintro ⟨t,ht,hi,rfl⟩
  exact (infinite_above_finite hk hf ha ht hi).mono (image_mono fun _ h => h.1)

theorem above_finite_iff (hk : Hereditary K) (hc : IsClosed K) (hf : ContinuousOn f K)
    (ha : StrictAntiOn f K) :
    fromAbove y (f '' {t ∈ K | t.Finite}) ↔ ∃ t ∈ K, t.Infinite ∧ f t = y := by
  refine ⟨fun h => above_infinite hc hf ha (h.mono (image_mono fun _ h => h.1)),?_⟩
  rintro ⟨t,ht,hi,rfl⟩
  exact infinite_above_finite hk hf ha ht hi

end ChainSpectra
