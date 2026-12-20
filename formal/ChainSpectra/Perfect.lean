import ChainSpectra.Kernel
import ChainSpectra.Maximal
import ChainSpectra.Criterion

/-! The perfect kernel consists exactly of the faces admitting
an infinite extension. The same description survives in the image. -/

open Set Topology Order
namespace ChainSpectra

variable {I Y : Type*} {s : Set I} {K : Set (Set I)}

theorem powerset_perfect (hs : s.Infinite) : Perfect (𝒫 s) := by
  have hk : Hereditary (𝒫 s) := fun _ _ h hsub => hsub.trans h
  apply perfect_iff_eq_derivedSet.mpr
  apply Subset.antisymm
  · intro t ht
    rcases t.finite_or_infinite with hf|hi
    · apply (finite_derived_iff hk hf).mpr
      exact (hs.diff hf).mono fun i h => ⟨h.2,insert_subset h.1 ht⟩
    · exact infinite_derived hk hi ht
  · intro t ht i hi
    obtain ⟨u,hu,_,ha⟩ := derived_cube.mp ht _ (finite_singleton i)
    exact hu ((ha i rfl).mp hi)

theorem kernel_iff (hk : Hereditary K) :
    s ∈ kernel K ↔ ∃ t ∈ K, s ⊆ t ∧ t.Infinite := by
  constructor
  · rintro ⟨P,hsub,hp,hs⟩
    obtain ⟨t,ht,hst,hi⟩ := perfect_extension hp hs
    exact ⟨t,hsub ht,hst,hi⟩
  · rintro ⟨t,ht,hst,hi⟩
    exact ⟨𝒫 t,fun _ h => hk ht h,powerset_perfect hi,hst⟩

variable [TopologicalSpace Y] [T2Space Y] {f : Set I → Y}

theorem kernel_image (hk : Hereditary K) (hc : IsClosed K)
    (hf : ContinuousOn f K) (hl : LocalCondition K f) :
    kernel (f '' K) = f '' kernel K := by
  obtain ⟨a,ha⟩ := stabilizes hc
  have h := tower_image hk hc hf hl
  have hi := (hc.isCompact.image_of_continuousOn hf).isClosed
  have hp : Perfect (tower (f '' K) a) := by
    apply perfect_iff_eq_derivedSet.mpr
    rw [← tower_succ hi,h,h,tower_succ hc,← perfect_iff_eq_derivedSet.mp ha]
  rw [stable_kernel ha,stable_kernel hp,h]

theorem kernel_image_iff (hk : Hereditary K) (hc : IsClosed K)
    (hf : ContinuousOn f K) (hl : LocalCondition K f) {y : Y} :
    y ∈ kernel (f '' K) ↔ ∃ s t, t ∈ K ∧ s ⊆ t ∧ t.Infinite ∧ f s = y := by
  rw [kernel_image hk hc hf hl]
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨t,ht,hst,hi⟩ := (kernel_iff hk).mp hs
    exact ⟨s,t,ht,hst,hi,he⟩
  · rintro ⟨s,t,ht,hst,hi,he⟩
    exact ⟨s,(kernel_iff hk).mpr ⟨t,ht,hst,hi⟩,he⟩

end ChainSpectra
