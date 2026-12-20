import ChainSpectra.Accumulation

/-! Lifting limit points through a continuous map on a compact set.
No assumption on the fibres is needed. -/

open Set Filter Topology
namespace ChainSpectra

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] {K : Set X} {f : X → Y}

theorem lift_derived (hc : IsCompact K) (hf : ContinuousOn f K) :
    derivedSet (f '' K) ⊆ f '' derivedSet K := by
  intro y hy
  by_contra hout
  let H := {x ∈ K | f x ≠ y}
  have hHK : H ⊆ K := fun _ h => h.1
  have hh : IsClosed H := by
    apply (isClosed_iff_derivedSet_subset _).mpr
    intro x hx
    have h := derivedSet_mono _ _ hHK hx
    exact ⟨(isClosed_iff_derivedSet_subset _).mp hc.isClosed h, fun e => hout ⟨x,h,e⟩⟩
  have hc' := ((hc.of_isClosed_subset hh hHK).image_of_continuousOn (hf.mono hHK)).isClosed
  have he : y ∈ closure (f '' H) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨z,hz,⟨x,hx,rfl⟩,hn⟩ := derived_near.mp hy U hU
    exact ⟨f x,hz,x,⟨hx,hn⟩,rfl⟩
  obtain ⟨x,hx,e⟩ := hc'.closure_subset he
  exact hx.2 e

end ChainSpectra
