import ChainSpectra.Product

/-! Transport ranks through a map that respects the ambient family only
in a neighbourhood of the point. The target need not be closed. -/

open Set Order Filter Topology
namespace ChainSpectra

universe u

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K U : Set X} {L : Set Y} {f : X → Y}

theorem transport (hu : IsOpen U) (hf : Continuous f) (hi : Function.Injective f)
    (hm : MapsTo f (K ∩ U) L) (a : Ordinal.{u}) :
    MapsTo f (tower K a ∩ U) (tower L a) := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [tower_zero] using hm
  | succ a ih =>
    rw [tower_next,tower_next]
    rintro x ⟨⟨hx,hd⟩,hxu⟩
    refine ⟨ih ⟨hx,hxu⟩,derived_near.mpr ?_⟩
    intro V hv
    have hw := inter_mem (hf.continuousAt.preimage_mem_nhds hv) (hu.mem_nhds hxu)
    obtain ⟨y,⟨hy,hyu⟩,ht,hne⟩ := derived_near.mp hd _ hw
    exact ⟨f y,hy,ih ⟨ht,hyu⟩,hi.ne hne⟩
  | limit a ha ih =>
    rw [tower_limit _ ha,tower_limit _ ha]
    rintro x ⟨hx,hxu⟩
    exact mem_iInter.mpr fun b => ih b.val b.property ⟨mem_iInter.mp hx b,hxu⟩

end ChainSpectra
