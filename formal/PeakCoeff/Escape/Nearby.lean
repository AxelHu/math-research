import PeakCoeff.Escape.Side

/-! For every sufficiently large odd period, there is a nearby phase
where the two pure periodic competitors tie and the mixed one beats
both. The neighborhoods can be arbitrarily small. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Set Filter Topology

variable {s : ℕ} (hs : 3≤s)
include hs

theorem near_arc {r : ℕ} {ω d : ℝ}
    (hc : argument s (threshold s) (fixed s r)∈smallArc s)
    (hw : threshold s<ω) (hu : ω+middle s<radius s)
    (hd : 0≤d) (hl : d≤fixed s r) : argument s ω d∈smallArc s := by
  have hp := positive hs
  have he := hc.1
  unfold argument at he ⊢
  constructor
  · linarith only [he,hw,div_le_div_of_nonneg_right hl hp.le]
  · linarith only [hu,div_nonneg hd hp.le]

theorem mixed_at_tie {r : ℕ} {ω : ℝ} (hr : Odd r)
    (hc : argument s (threshold s) (fixed s r)∈smallArc s)
    (hw : threshold s<ω) (hu : ω+middle s<radius s)
    (he : pure s ω r=pure s ω (r+2)) :
    pure s ω r < pairedMean s ω r ∧
    2*mean s ω+2*pairedMean s ω r ≤ average s (-angle s+ω) := by
  have hp := positive hs
  have h := spacing_ratio hs hr.pos
  have hl := sub_pos.mp ((mul_pos (pow_pos hp 2) h.1).trans h.2)
  have hx := mixed_positive hs hr.pos (show 0<r+2 by omega)
  exact at_crossing hs hr (near_arc hs hc hw hu hx.le hl.le)
    (near_arc hs hc hw hu (fixed_positive hs hr.pos).le le_rfl) he

theorem mixed_crossings {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r : ℕ in atTop, Odd r →
      ∃ ω∈Ioo (threshold s) (threshold s+ε),
        pure s ω r=pure s ω (r+2) ∧
        pure s ω r < pairedMean s ω r ∧
        2*mean s ω+2*pairedMean s ω r ≤ average s (-angle s+ω) := by
  let δ := min (threshold s+ε) (min π (radius s-middle s))
  have hd : threshold s<δ := by
    have hh := (center_mem hs).2
    unfold center at hh
    exact lt_min (by linarith only [hε]) (lt_min
      (by linarith only [(angle_range hs).2,pi_pos]) (by linarith only [hh]))
  have hπ : δ≤π := (min_le_right _ _).trans (min_le_left _ _)
  have hu : δ≤radius s-middle s := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [root hs hd hπ,critical_arc hs] with r h hc hr
  obtain ⟨ω,hω,he⟩ := h hr
  exact ⟨ω,⟨hω.1,hω.2.trans_le (min_le_left _ _)⟩,he,
    mixed_at_tie hs hr hc hω.1 (by linarith only [hu,hω.2]) he⟩

end PeakEscape
