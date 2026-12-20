import ChainSpectra.Sections

/-! The two directions use the same hypotheses and the same
quantification over compact subrectangles. -/

open Set Order
namespace ChainSpectra

universe u

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space X] [T2Space Y] [T2Space Z] {K : Set X} {L : Set Y} {f : X × Y → Z}

theorem separate_iff (hc : IsCompact K) (hd : IsCompact L)
    (hf : ContinuousOn f (K ×ˢ L)) :
    Separate f K L ↔
      ∀ A ⊆ K, IsCompact A → ∀ B ⊆ L, IsCompact B → ∀ d : Ordinal.{u},
        tower (f '' (A ×ˢ B)) d = f '' tower (A ×ˢ B) d := by
  constructor
  · intro h A ha hca B hb hcb d
    exact rectangle_image hca hcb (hf.mono (prod_mono ha hb)) (h.mono ha hb) d
  · intro h
    apply separate_of_rectangles hc hd hf
    intro A ha hca B hb hcb
    have hi := ((hca.prod hcb).image_of_continuousOn (hf.mono (prod_mono ha hb))).isClosed
    have he := h A ha hca B hb hcb (succ 0)
    rwa [tower_succ hi,tower_succ (hca.prod hcb).isClosed,tower_zero,tower_zero] at he

end ChainSpectra
