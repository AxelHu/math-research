import HolomorphicOverlaps.PlaneJets

/-!
# Every complex quadratic velocity by real linear operations alone
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Topology

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {μ u : ℂ}
  {G : Space}

def quadratic (a b c z : ℂ) := a + b * z + c * z^2

theorem Chart.quadratics (h : Chart Ω φ f μ) (hG : CompactClosed Ω G)
    (hu : u ≠ 0) (hg : Directions φ G u) (a b c : ℂ) :
    Carries φ G (quadratic a b c) := by
  have hc := h.constants hG hu hg
  obtain ⟨w, hw⟩ := h.bend
  let g := word φ w
  have hr : Regular Ω g := h.regular w
  have hp : Carries φ G (inverseDerivative g) := by
    convert (hc 1).by_word hG h.letters w using 1
    funext z
    simp [g, pullback, inverseDerivative]
  have hid := h.linear_field hG hc hp (hr.reciprocal _ h.zero) hw
  have hq : Carries φ G (centered g) := by
    convert (hid.sub (hc (g 0))).by_word hG h.letters w using 1
  have ha : AnalyticAt ℂ (centered g) 0 :=
    ((hr.analytic _ h.zero).sub analyticAt_const).mul (hr.reciprocal _ h.zero)
  have hs := h.square_field hG hc hid hq ha (hr.centered_second h.domain h.zero hw)
  exact ((hc a).add (hid.scale b)).add (hs.scale c)

theorem Chart.available (h : Chart Ω φ f μ) (hu : u ≠ 0)
    (hg : ∀ w : List ι, Available Ω φ (fun z => u * inverseDerivative (word φ w) z))
    (a b c : ℂ) : Available Ω φ (quadratic a b c) :=
  (h.quadratics (captures_attainable h.domain).closed hu hg a b c).mem

theorem Chart.follow (h : Chart Ω φ f μ) (hu : u ≠ 0)
    (hg : ∀ w : List ι, Available Ω φ (fun z => u * inverseDerivative (word φ w) z))
    (a b c : ℂ) {J K : Set ℂ} {T ε : ℝ} {X : ℝ → ℂ → ℂ}
    (hk : IsCompact K) (hs : K ⊆ Ω) (hp : Paths (quadratic a b c) J K T X)
    (he : 0 < ε) : Follows Ω φ J K T X ε :=
  (h.available hu hg a b c).follow h.domain hk hs hp he

end HolomorphicOverlaps
