import CutOverlaps.PacketGainGuardRate

/-! Retain the calibration from polynomial returns before imposing
a precision schedule. Only the compact test set is fixed here. -/

noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open CutOverlaps.History
open scoped Classical
namespace DistinctPressure.PacketGain.Guarding

variable {ι : Type*} {Ω Δ K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}

def Charges (Ω K : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ (U : Type) [Fintype U] [Nonempty U] [DecidableEq U] (c : Coding ι U m),
    ∃ σ > 0, ∃ M : ℕ, 0 < M ∧ ∃ cost > 0, Charge Ω K (c.map φ) σ M cost

theorem polynomial_charges (i : ι) (dom : Neighborhood Ω Δ φ) (conn : IsPreconnected Ω)
    (chart : ConformalMap Δ H) (origin : (0:ℂ) ∈ H '' Ω)
    (all : AllTraces (H '' Δ) (reindex Δ H φ))
    (hk : IsCompact K) (hs : K ⊆ Ω) : Charges Ω K φ := by
  obtain ⟨o,ho,hzero⟩ := origin
  have live : Ω.Nonempty := ⟨o,ho⟩
  obtain ⟨L,hL,buffer,sub⟩ := dom.guard chart
  have gd : GuardDomain (H '' Δ) (H '' Ω) L (reindex Δ H φ) :=
    dom.guardDomain chart live hL buffer sub
  have ctx : Surface (H '' Δ) (reindex Δ H φ) (H '' Ω) L :=
    ⟨chart.image_open (Subset.refl _) dom.outer,chart.image_open dom.sub dom.domain,
      gd.inner,hL,sub,fun i => (gd.letters i).maps,gd.injective,gd.returns⟩
  obtain ⟨p,R,cell⟩ := ctx.arena_above ⟨o,ho,hzero⟩ all
  obtain ⟨e,he,ha,action⟩ := cell.disk_action i gd.letters (lifted_room p cell.pos)
    Four.ports.inverse Four.ports.distinct
  filter_upwards [action 1 zero_lt_one] with m hm
  obtain ⟨W,a,hw⟩ := hm
  intro U hfin hne hdec c
  obtain ⟨v,hη⟩ := hw.calibrate dom chart live gd c ha Four.ports.distinct he (α := 1) (by norm_num)
    (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨M,hM,hg⟩ := v.rate Four.ports ha he hη cell.holder conn hk hs
  exact ⟨v.σ,v.chart_bounds.radius,M,hM,charge_of_rate v hg⟩

end DistinctPressure.PacketGain.Guarding
