import CutOverlaps.ClockPacketRowsAll
import CutOverlaps.PacketGainSampleGeometry

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

/-- The clock hypothesis follows from the original generators and
the dimension gap, uniformly for every sequence of prepared packets.
No quantitative separation or chart assumption is required here. -/
theorem geometry (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) Line.segment)
    (moves : ¬ ∃ x ∈ unitInterval, G.map f x = x ∧ G.map g x = x)
    (compact : IsCompact K) (live : K.Nonempty) (small : (dimH K).toReal < 1) :
    Stage.Geometry G K f g := by
  obtain ⟨D⟩ := History.Jet.data G.mapsTo hol (History.Markers.interval G hol).slope
  intro N n s h Q pn ps clock high prep C τ pt
  obtain ⟨J,low⟩ := clock
  let A := scaleCap G N
  let E := Pressure.bits D.maximum
  have system : ∀ᶠ i in atTop, Costs (Q i) E (2*rate G*n i) (A*n i) :=
    prep.mono fun _ h => h.costs D
  have prices : ∀ᶠ i in atTop, price (Q i).ν id ≤ N*n i := by
    filter_upwards [prep] with i pi
    obtain ⟨_,_,_,le⟩ := pi
    exact le
  obtain ⟨R,η,pη,good⟩ := at_all_scales E A (rate_pos G) compact live small
  have freq : ∀ᶠ i in atTop, Frequent (Q i) R (n i) η := by
    filter_upwards [system,pn.eventually good] with i costs sure
    exact sure _ costs
  obtain ⟨M,pm,deep⟩ := large_multiplier (totalDepth A C) (rate_pos G)
  obtain ⟨U,pu,cheap⟩ := large_multiplier N (by positivity : 0 < τ/4)
  have slack : (N:ℝ) ≤ τ/4*U := by rw [mul_comm]; linarith only [cheap]
  obtain ⟨x,hx,gx,d,B,reg,acc⟩ := setup D hol moves U (totalDepth A C)
  obtain ⟨a,b,c,width,rule,precise,layers⟩ := tune reg.1 pη pt C d
  obtain ⟨m,L,β,pb,ub,ready⟩ := fixed hx gx reg d rule pn ps low high prep freq
  have loc (i : Fin d) : nodes G f x d i ∈ Line.segment := line_maps _ hx
  exact rows_all pn (rate_pos G) pt C N A prices system loc reg.1 precise slack pu deep pm
    width layers pb ub acc ready

end DistinctPressure.PacketGain.Clock
