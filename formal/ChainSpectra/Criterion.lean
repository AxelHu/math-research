import ChainSpectra.Ordinal
import ChainSpectra.Necessity

/-! A necessary and sufficient local test for exact commutation
of the image and every ordinal derivative on every closed subfamily. -/

open Set Order
namespace ChainSpectra

universe v

variable {I Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {K : Set (Set I)} {f : Set I → Y}

theorem local_iff_fans (hk : Hereditary K) (hf : ContinuousOn f K) :
    LocalCondition K f ↔
      ∀ s ∈ K, s.Finite → ∀ B ⊆ extensions K s, B.Infinite →
        f s ∈ derivedSet (f '' fan s B) := by
  refine ⟨?_,local_of_fans hk hf⟩
  intro h s hs he B hB hinf
  have hsub := fan_subset hk hs hB
  rw [derived_image (fan_hereditary _ _) (fan_closed he _) (hf.mono hsub) (h.mono hsub)]
  exact ⟨s,fan_derived he hinf (fun _ hi => (hB hi).1),rfl⟩

theorem criterion (hk : Hereditary K) (hf : ContinuousOn f K) :
    LocalCondition K f ↔
      ∀ H ⊆ K, IsClosed H → Hereditary H → ∀ a : Ordinal.{v},
        tower (f '' H) a = f '' tower H a := by
  constructor
  · intro h H hsub hc hh
    exact tower_image hh hc (hf.mono hsub) (h.mono hsub)
  · intro h
    apply (local_iff_fans hk hf).mpr
    intro s hs he B hB hinf
    have hsub := fan_subset hk hs hB
    have hc := fan_closed he B
    have hi := (hc.isCompact.image_of_continuousOn (hf.mono hsub)).isClosed
    have ht := h _ hsub hc (fan_hereditary _ _) (succ 0)
    rw [tower_succ hi,tower_succ hc,tower_zero,tower_zero] at ht
    rw [ht]
    exact ⟨s,fan_derived he hinf (fun _ hi => (hB hi).1),rfl⟩

end ChainSpectra
