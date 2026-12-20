import ChainSpectra.Transport

/-! At the last level of a product both coordinates must be at
their own last level, even if the two heights are different. -/

open Set Order
namespace ChainSpectra

universe u

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {K : Set X} {L : Set Y} {a b : Ordinal.{u}}

theorem level_le (he : tower K (succ a) = ∅) {x : X} (h : x ∈ tower K b) :
    b ≤ a := by
  apply le_of_not_gt
  intro hlt
  have hx := tower_anti K (succ_le_of_lt hlt) h
  rw [he] at hx
  exact hx

variable [T2Space X] [T2Space Y]

theorem last_product (hc : IsCompact K) (hd : IsCompact L)
    (ha : tower K (succ a) = ∅) (hb : tower L (succ b) = ∅) :
    tower (K ×ˢ L) (nsum a b) = tower K a ×ˢ tower L b := by
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨i,j,hx,hy,hle⟩ := product_split hc.isClosed hd.isClosed h
    have hia := level_le ha hx
    have hjb := level_le hb hy
    have hai : a ≤ i := le_of_not_gt fun hlt =>
      (not_lt_of_ge hle) (lt_of_le_of_lt (nsum_mono le_rfl hjb) (nsum_strict_left b hlt))
    have hbj : b ≤ j := le_of_not_gt fun hlt =>
      (not_lt_of_ge hle) (lt_of_le_of_lt (nsum_mono hia le_rfl) (nsum_strict_right a hlt))
    exact ⟨tower_anti _ hai hx,tower_anti _ hbj hy⟩
  · rintro ⟨hx,hy⟩
    have h := separate_lower hc hd continuousOn_id (separate_id K L) a b x hx y hy
    rwa [image_id] at h

end ChainSpectra
