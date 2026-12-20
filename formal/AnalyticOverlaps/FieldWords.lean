import AnalyticOverlaps.FieldLabels

/-!
# Constant translations by ratios of positive words

On every compact subset the zoomed comparison maps are eventually
represented by a common inner list appended to both original lists.
The original generators only have to agree with the linear and binary
formulas on the given open domain.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {P Q W G U V : MapSeq} {R : ℝ} {Ω K J : Set ℂ}

lemma Translations.eventual_maps (h : Translations P Q W G U V R)
    (ho : IsOpen Ω) (hΩ : Ω ⊆ closedBall 0 R) (hc : IsCompact K) (hk : K ⊆ Ω) :
    ∀ᶠ j : ℕ in atTop, MapsTo (U j) K Ω ∧ MapsTo (V j) K Ω := by
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open ho hk
  obtain ⟨_, _, hpair⟩ := h.estimates
  have ht : Tendsto (fun j => 2 * ‖step (G j) (W j)‖) atTop (𝓝 0) := by
    simpa using h.small.norm.const_mul 2
  filter_upwards [hpair, ht.eventually (gt_mem_nhds hδ)] with j hj he
  constructor
  · intro z hz
    apply hsub
    exact mem_thickening_iff.mpr ⟨z, hz, by
      rw [dist_eq_norm]
      exact (hj.displacement _ (hΩ (hk hz))).trans_lt he⟩
  · intro z hz
    apply hsub
    exact mem_thickening_iff.mpr ⟨z, hz, by
      rw [dist_eq_norm]
      exact (hj.displacementRev _ (hΩ (hk hz))).trans_lt he⟩

variable {ι : Type*} {φ : ι → ℂ → ℂ} {p q t : ℕ → List ι}

/-- Actual branch identities for the two elementary words. -/
structure WordRatios (φ : ι → ℂ → ℂ) (p q : ℕ → List ι) (U V : MapSeq) (Ω : Set ℂ) : Prop where
  length : ∀ j, (p j).length = (q j).length
  equations : ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ j : ℕ in atTop,
    MapsTo (U j) K Ω ∧ MapsTo (V j) K Ω ∧
    (∀ z ∈ K, word φ (p j) (U j z) = word φ (q j) z) ∧
    (∀ z ∈ K, word φ (q j) (V j z) = word φ (p j) z)

lemma Translations.wordRatios
    (h : Translations (word φ ∘ p) (word φ ∘ q) W G U V R)
    (ho : IsOpen Ω) (hΩ : Ω ⊆ closedBall 0 R)
    (he : ∀ j, (p j).length = (q j).length) (ht : ∀ j, EqOn (word φ (t j)) (G j) Ω) :
    WordRatios φ (fun j => t j ++ p j) (fun j => t j ++ q j) U V Ω := by
  refine ⟨fun j => by simp [he], ?_⟩
  intro K hc hk
  obtain ⟨_, _, hpair⟩ := h.estimates
  filter_upwards [h.eventual_maps ho hΩ hc hk, hpair] with j hm hj
  refine ⟨hm.1, hm.2, ?_, ?_⟩
  · intro z hz
    rw [word_append, word_append, Function.comp_apply, Function.comp_apply,
      ht _ (hm.1 hz), ht _ (hk hz)]
    exact hj.forward z (hΩ (hk hz))
  · intro z hz
    rw [word_append, word_append, Function.comp_apply, Function.comp_apply,
      ht _ (hm.2 hz), ht _ (hk hz)]
    exact hj.backward z (hΩ (hk hz))

variable {a σ d ρ D b : ℝ} {n : ℕ → ℕ} {v : Bool → List ι} {ℓ : ℕ} {i : ι}

/-- Every pair is extended by exactly (k + ℓ) · depth(n_j) letters.
For the compact-open realization of the constant field, use the
forward and backward limits in Translations, with WordRatios.equations. -/
theorem word_translations (hB : Blocks (word φ ∘ v) Ω σ ρ D)
    (hS : Separated (word φ ∘ v) J σ d) (hv : ∀ s, (v s).length = ℓ)
    (hR : 0 < R) (hΩ : Ω ⊆ closedBall 0 R) (hc : IsCompact J) (hJ : J ⊆ Ω)
    (hi : Branch Ω (φ i)) (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha : 0 < |a|) (ha' : |a| < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (he : ∀ j, (p j).length = (q j).length) (hn : Tendsto n atTop atTop)
    (hz : ∀ᶠ j : ℕ in atTop, Budget (word φ (p j)) (word φ (q j)) (W j) Ω J d b (n j)) :
    ∃ (k : ℕ) (t : ℕ → List ι) (G U V : MapSeq),
      0 < k ∧ (∀ j, (t j).length = (k + ℓ) * depth (n j)) ∧
      (∀ j, EqOn (word φ (t j)) (G j) Ω) ∧
      Translations (word φ ∘ p) (word φ ∘ q) W G U V R ∧
      WordRatios φ (fun j => t j ++ p j) (fun j => t j ++ q j) U V Ω := by
  obtain ⟨r, hr, hsub⟩ := hc.exists_cthickening_subset_open hB.open_domain hJ
  have hroom (x : ℂ) (hx : x ∈ J) : closedBall x r ⊆ Ω :=
    (closedBall_subset_cthickening hx r).trans hsub
  obtain ⟨k, w, U, V, hk, h⟩ := constant_translation (P := word φ ∘ p) (Q := word φ ∘ q)
    hB hS hR hr hroom ha ha' hb hb' hn hz
  let t := fun j => zoomList v i k (depth (n j)) (w j)
  let G := fun j => zoomWord (word φ ∘ v) (a ^ k) (depth (n j)) (w j)
  have ht (j : ℕ) : EqOn (word φ (t j)) (G j) Ω := word_zoomList hi hlin (w j)
  exact ⟨k, t, G, U, V, hk, fun j => zoomList_length hv (w j), ht, h,
    h.wordRatios hB.open_domain hΩ he ht⟩

end AnalyticOverlaps.Field
