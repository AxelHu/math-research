import CutOverlaps.PacketGainGuardFamily
import CutOverlaps.HistoryComplexOpen
import HolomorphicOverlaps.PlanePhysical
import CutOverlaps.HistoryComplexPad

/-! Retain the calibration of the polynomial returns before imposing a
precision schedule on the target family. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

open Components

variable {A : Type*} {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

theorem original (h : OriginalDisks Four.Label Ω φ f o) (ho : o ∈ Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact K) (hs : K ⊆ Ω) :
    Charges Ω K φ := by
  obtain ⟨Δ, H, L, hΔ, hl, _, hu⟩ := h.calibrated ho
  have h₀ : 0 ∈ H '' Ω := ⟨o, ho, hl.origin⟩
  have hd := hl.toConformalMap.image_open hΔ.sub hΔ.domain
  obtain ⟨r, hr, hp⟩ := nhds_basis_closedBall.mem_iff.mp (hd.mem_nhds h₀)
  obtain ⟨e, he, ha, hh⟩ := hu 0 r (Four.row r) Four.inverse hp (Four.room hr)
    Four.ports.inverse Four.ports.distinct
  filter_upwards [hh 1 zero_lt_one] with m hm
  obtain ⟨W, a, _, _, hv⟩ := hm
  intro U hfin hne hdec c
  obtain ⟨v, hη⟩ := hv U c 1 1 zero_lt_one zero_lt_one
  obtain ⟨M, hM, hg⟩ := v.rate Four.ports ha he hη hp hc hk hs
  exact ⟨v.σ,v.chart_bounds.radius,M,hM,charge_of_rate v hg⟩

theorem nonreal [Finite A] (family : RealMultipliers.OpenFamily Δ φ)
    (nr : ¬ RealMultipliers.AllReal Δ φ) (nonlinear : ¬ AffineIn Δ φ)
    (compact : IsCompact I) (live : I.Nonempty) (seen : I ⊆ Ω)
    (inv : ∀ i, MapsTo (φ i) I I) (dom : DomainSystem Ω W φ)
    (sub : Ω ⊆ Δ) (fail : ¬ ExponentialLower φ I) : Charges Ω I φ := by
  obtain ⟨w,o,h⟩ := open_nonreal family nr nonlinear
  have localSys := restrict_nonreal family.op family.conn.isPreconnected
    (open_regular family) (fun i => (family.letter i).inj) (open_trapped family)
    h compact live seen inv dom.domain sub
    (fun i => (dom.returns i).mono_left subset_closure)
  exact original (dom.from_failure Four.Label localSys compact live seen inv fail)
    localSys.center dom.connected compact seen

end CutOverlaps.History.Sets.Shield
