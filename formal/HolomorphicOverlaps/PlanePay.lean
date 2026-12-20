import HolomorphicOverlaps.PlaneDirect

/-!
# From the original state identities to an unavoidable entropy increase
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Guard Set

variable {ι κ I : Type*} {U : Type} {Ω Δ L K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)} {p : ℂ}
  {δ e a α r ε t : ℝ} {m k : ℕ} {c : Coding ι U m} {u : Bool → κ}
  [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ} {E : I → Prop}
  {C N : Cut I} {T : Transition w₀ E C N U} {P Q : I → ℂ → ℂ}

theorem Calibration.prevents (v : Calibration Ω Δ L φ H c A b W δ e a α)
    (pw : Power A (H '' Ω) (H '' K) e r a) (ports : Ports b u)
    (ha : A.Room p r e) (he : 0 < e) (hη : v.η ≤ 1) (hK : K ⊆ Ω)
    (hs : Realized T Ω (c.map φ) P Q v.σ ε)
    (hm : ∀ i, E i → Moves Ω K (Q i) t) (hk : 0 < k)
    (hl : v.M * (v.upper * ε) ≤ (1/2 : ℝ)^(pw.loss*k))
    (ht : (1/2 : ℝ)^k ≤ v.lower * t) :
    Prevents T W c u := by
  obtain ⟨S, R, hr, hc, hx⟩ := hs.chart v.domain v.chart v.chart_bounds v.bounds.control
  intro f hf w hw h₁
  have h := v.bounds.control.intertwines v.guard v.action hc hx f hf
  have hy := living c f hf v.bounds.nonempty
  have hη' := v.bounds.control.half.trans (half_le_self he.le)
  have hu : Intertwines A b W (graph W c f) R e ((1/2 : ℝ)^(pw.loss*k)) :=
    ⟨h.inverse, fun s y hy z hz => (h.edge s y hy z hz).trans hl⟩
  refine pw.obstruction ports ha v.action hu hc he hη' hη ?_ hk (by positivity)
    le_rfl ht hw h₁
  intro s y hy'
  exact hr.moves hs.output hm hK v.chart_bounds v.chart v.domain.sub y (h.target hy s y hy')

end HolomorphicOverlaps.Packet
