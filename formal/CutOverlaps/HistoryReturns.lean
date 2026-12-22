import CutOverlaps.HistoryPorts

/-! Real polynomial infinitesimal motions on one common complex chart
suffice for the history estimate of PlaneEstimate. There is no need
for a nonreal multiplier or for complex velocities along the real axis. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open HolomorphicOverlaps.History

variable {ι : Type*} {Ω Δ K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}

theorem polynomial_returns (i : ι) (dom : Neighborhood Ω Δ φ) (conn : IsPreconnected Ω)
    (chart : ConformalMap Δ H) (origin : (0:ℂ) ∈ H '' Ω)
    (all : AllTraces (H '' Δ) (reindex Δ H φ))
    (hk : IsCompact K) (hs : K ⊆ Ω) : ReturnFamily Ω K φ := by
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
  intro U hfin hdec c α hα
  obtain ⟨v,hη⟩ := hw.calibrate dom chart live gd c ha Four.ports.distinct he hα
    (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨M,hM,hg⟩ := v.rate Four.ports ha he hη cell.holder conn hk hs
  refine ⟨v.σ,v.chart_bounds.radius,M,hM,_,v.bounds.positive,?_⟩
  intro I hI hdecI hne w₀ E n J C hw ht hstart hend hJ hj
  exact hg.law C hw ht hstart hend hJ hj

theorem polynomial_suppression [Finite ι] (i : ι)
    (dom : Neighborhood Ω Δ φ) (conn : IsPreconnected Ω)
    (chart : ConformalMap Δ H) (origin : (0:ℂ) ∈ H '' Ω)
    (all : AllTraces (H '' Δ) (reindex Δ H φ)) : Suppression Ω Δ φ := by
  obtain ⟨o,ho,hzero⟩ := origin
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (dom.domain.mem_nhds ho)
  have live : (interior (closedBall o r)).Nonempty :=
    ⟨o,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds o hr)⟩
  obtain ⟨g⟩ := monitor dom (isCompact_closedBall o r) sub live
  exact g.suppression (polynomial_returns i dom conn chart
    ⟨o,ho,hzero⟩ all (isCompact_closedBall o r) sub)

end CutOverlaps.History
