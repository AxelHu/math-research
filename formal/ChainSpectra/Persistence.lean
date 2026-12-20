import ChainSpectra.OneSided

/-! The strict upper accumulation set is unchanged at every ordinal
stage, even if many finite chains give the same value. -/

open Set
namespace ChainSpectra

variable {I Y : Type*} [PartialOrder Y] {K : Set (Set I)} {f : Set I → Y}

theorem anti_local (ha : StrictAntiOn f K) : LocalCondition K f := by
  apply change_implies_local
  intro s hs _ i hi
  exact (ha hs hi.2 ⟨subset_insert _ _,fun h => hi.1 (h (mem_insert _ _))⟩).ne

variable [TopologicalSpace Y] [T2Space Y]

theorem above_tower_iff (hk : Hereditary K) (hc : IsClosed K) (hf : ContinuousOn f K)
    (ha : StrictAntiOn f K) (a : Ordinal) (y : Y) :
    fromAbove y (tower (f '' K) a) ↔ fromAbove y (f '' K) := by
  refine ⟨fun h => h.mono (tower_subset _ _),?_⟩
  intro h
  obtain ⟨s,hs,hi,he⟩ := (above_iff hk hc hf ha).mp h
  rw [tower_image hk hc hf (anti_local ha)]
  apply (above_iff (hk.tower hc a) (tower_closed hc a) (hf.mono (tower_subset _ _))
    (ha.mono (tower_subset _ _))).mpr
  have hp : 𝒫 s ⊆ K := fun _ hsub => hk hs hsub
  exact ⟨s,perfect_subset_tower (powerset_perfect hi) hp a Subset.rfl,hi,he⟩

end ChainSpectra
