import ChainSpectra.Fan

/-! If a finite face has infinitely many invisible extensions,
a closed hereditary subfamily witnesses failure at the first derivative. -/

open Set Topology
namespace ChainSpectra

variable {I Y : Type*} {K : Set (Set I)} {s : Set I} {f : Set I → Y}

theorem fan_constant {x y : Set I} (hx : x ⊆ s)
    (he : f x = f s) (hy : y ∈ fan s (invisible K f s)) (ha : agrees x y s) :
    f y = f s := by
  have hxy : x ⊆ y := fun j hj => (ha j (hx hj)).mp hj
  by_cases h : y ⊆ s
  · have e : y = x := Subset.antisymm (fun j hj => (ha j (h hj)).mpr hj) hxy
    rwa [e]
  obtain ⟨i,hi,his⟩ := Set.not_subset.mp h
  obtain ⟨hb,hsub⟩ := fan_outside hy hi his
  have e : y = insert i x := by
    refine Subset.antisymm ?_ (insert_subset hi hxy)
    intro j hj
    rcases hsub hj with h'|h'
    · exact .inl h'
    · exact .inr ((ha j h').mpr hj)
  rw [e]
  exact hb.2 x hx he

theorem fan_not_derived [TopologicalSpace Y] [T2Space Y]
    (hk : Hereditary K) (hf : ContinuousOn f K) (hs : s ∈ K) (he : s.Finite) :
    f s ∉ derivedSet (f '' fan s (invisible K f s)) := by
  let H := fan s (invisible K f s)
  let R := {t ∈ H | f t ≠ f s}
  have hr : closure R ⊆ H :=
    closure_minimal (fun _ h => h.1) (fan_closed he _)
  have hHK : H ⊆ K := fan_subset hk hs (fun _ h => h.1)
  have hc := (isClosed_closure.isCompact.image_of_continuousOn
    (hf.mono (hr.trans hHK))).isClosed
  intro h
  have hmem : f s ∈ closure (f '' closure R) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨_,hu,⟨t,ht,rfl⟩,hn⟩ := derived_near.mp h U hU
    exact ⟨f t,hu,t,subset_closure ⟨ht,hn⟩,rfl⟩
  obtain ⟨x,hx,heq⟩ := hc.closure_subset hmem
  have hd : x ∈ derivedSet H := by
    apply derived_near.mpr
    intro U hU
    obtain ⟨y,hy,hy',hn⟩ := mem_closure_iff_nhds.mp hx U hU
    exact ⟨y,hy,hy', fun e => hn (e.symm ▸ heq)⟩
  obtain ⟨y,ha,hy,hne⟩ := mem_closure_iff_nhds.mp hx _ (agrees_nhds x he)
  exact hne (fan_constant (fan_derived_subset he hd) heq hy ha)

theorem local_of_fans [TopologicalSpace Y] [T2Space Y]
    (hk : Hereditary K) (hf : ContinuousOn f K)
    (h : ∀ s ∈ K, s.Finite → ∀ B ⊆ extensions K s, B.Infinite →
      f s ∈ derivedSet (f '' fan s B)) : LocalCondition K f := by
  intro s hs he
  by_contra hinf
  exact fan_not_derived hk hf hs he (h s hs he _ (fun _ hi => hi.1) hinf)

end ChainSpectra
