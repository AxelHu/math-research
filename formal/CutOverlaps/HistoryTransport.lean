import CutOverlaps.HistoryAnalytic

/-! A common interval of positive letters transmits a small displacement
back to the preceding target. This argument uses only the one-letter
analytic continuation estimate and exact inverse-branch identities. -/
noncomputable section
open Set MobiusOverlaps.Cuts HolomorphicOverlaps HolomorphicOverlaps.History
  AnalyticOverlaps.Guard
open scoped Classical
namespace CutOverlaps.History
open Components Slots

open AnalyticOverlaps.Field
variable {A : Type*} {φ : A → ℂ → ℂ} {U V Ω O : Set ℂ} {x y : Path A}
  {b d P n : ℕ} {R Q : ℂ → ℂ}

theorem Solution.origin (h : Solution φ U V 0 x y R) (z : ℂ) (hz : z ∈ U) :
    R z = z := h.identifies z hz

theorem Solution.sends (q : RegularSystem φ U V)
    (h : Solution φ U V b x y R) (j : Solution φ U V (b+d) x y Q)
    (z : ℂ) (hz : z ∈ U) :
    R (AnalyticOverlaps.Field.word φ (letters x b d) z) =
      AnalyticOverlaps.Field.word φ (letters y b d) (Q z) := by
  have stay : MapsTo (AnalyticOverlaps.Field.word φ (letters x b d)) U U :=
    word_maps (fun a _ ha => q.forward a (q.sub ha)) _
  apply injective_word q b y (h.maps (stay hz))
    (word_maps (fun a _ ha => q.sub (q.forward a ha)) _ (j.maps hz))
  have e := j.identifies z hz
  rw [append,append, Function.comp_apply,Function.comp_apply] at e
  rw [h.identifies _ (stay hz),e]

theorem Solution.near_product (q : RegularSystem φ U V)
    (h : Solution φ U V d x y R) (z : ℂ) (hz : z ∈ U) :
    dist (composeMaps φ d x z) (composeMaps φ d y z) ≤ ‖R z - z‖ := by
  rw [← h.identifies z hz, ← dist_eq_norm]
  exact nonexpanding q d y (h.maps hz) (q.sub hz)

theorem Solution.back (q : RegularSystem φ U V) (dom : Neighborhood Ω O φ)
    (sub : O ⊆ U) (prop : ∀ i, Propagation.Reach O (φ i '' closure Ω) (closure Ω) P)
    (h : Solution φ U V b x y R) (j : Solution φ U V (b+d) x y Q)
    (small : ∀ z ∈ O, ‖R z - z‖ ≤ 1)
    (same : block b d x = block b d y)
    (output : ∀ z ∈ closure Ω, ‖Q z - z‖ ≤ tolerance ((P^d*n:ℕ):ℝ)) :
    ∀ z ∈ closure Ω, ‖R z - z‖ ≤ tolerance n := by
  have hU : O ⊆ interior U := (subset_interior_iff_isOpen.mpr dom.outer).trans
    (interior_mono sub)
  have bound : Propagation.UnitBound O (fun z => R z-z) :=
    ⟨((h.analytic.mono hU).differentiableOn.sub differentiableOn_id),small⟩
  have atImage : ∀ z ∈ AnalyticOverlaps.Field.word φ (letters x b d) '' closure Ω,
      ‖R z - z‖ ≤ (1/2:ℝ)^(P^(letters x b d).length*n) := by
    rintro _ ⟨z,hz,rfl⟩
    have hu := sub (dom.contains hz)
    have e : letters y b d = letters x b d := by rw [letters,letters,same]
    rw [Solution.sends q h j z hu, e, ← dist_eq_norm, letters_length,← tolerance_nat, act]
    exact (nonexpanding q d _ (j.maps hu) (q.sub hu)).trans
      (by rw [dist_eq_norm]; exact output z hz)
  rw [tolerance_nat]
  exact Propagation.Reach.through_word dom.letters prop (letters x b d) _ bound n atImage

end CutOverlaps.History
