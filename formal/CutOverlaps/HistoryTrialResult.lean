import CutOverlaps.HistoryTrialChoice
import CutOverlaps.HistoryTrialClock
import CutOverlaps.HistoryTrialChecks
import CutOverlaps.ClockPacketGeometry
import CutOverlaps.PacketGainSlotsTrials

/-! Construction of all slot experiments from the original nonprojective
system, the two independent gate and guard estimates, and no conditions on
the old law beyond its original-word representation and slot template. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

set_option maxHeartbeats 1800000 in
theorem trials (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (np : ¬ Markers.Projective G.map)
    (compact : IsCompact K) (live : K.Nonempty)
    (pre : G.family.system.Preimages K) (inv : Invariant G K)
    (hd : 0 < (dimH K).toReal) (thin : (dimH K).toReal < 1)
    {w : ℕ → LipEnd unitInterval → ℝ} (valid : ∀ n, G.family.system.Target n (w n))
    (gain : Gate.Available G) {S₀ : SlotLaw G} (guards : SlotLaw.Guards S₀ analytic inv κ)
    {b : ℕ} (hb : 0 < (b:ℝ)) :
    S₀.Trials analytic inv valid κ b hb := by
  obtain ⟨D⟩ := Jet.data G.mapsTo analytic (Markers.interval G analytic).slope
  let f := Classical.arbitrary σ
  obtain ⟨g,diff⟩ := Stage.different G f moves
  have geom := Clock.geometry analytic diff compact live thin
  intro ε pe small o r tpl J _ ζ hz tiny τ tol
  obtain ⟨A,short⟩ := r.short
  obtain ⟨u⟩ := choose_plan D analytic compact live pre hd thin gain A (b+1) J
    pe (by linarith only [small])
  refine ⟨u.firstScale,fun n => Cylinder.anchor G f (Stage.portion ε n),?_⟩
  intro c start j hj mono
  obtain ⟨k,N,cap,s,active,marks,F,test⟩ := u.select r analytic moves np f c
  obtain ⟨C,timely⟩ := u.timely marks
  have checks := u.checks f g marks r analytic inv tpl guards short start hz tiny
  have grow := mono.tendsto_atTop
  let pack := fun i => u.sample f g marks (j i)
  let hm := fun i => copies_positive o hb (hj i)
  let q := fun i => (pack i).draw r analytic inv (valid (j i)) (hj i) (hm i)
  let lab := fun i => (pack i).packetLabel r analytic inv (valid (j i)) (hj i) (hm i) c
  have rows : ∀ᶠ i in atTop,
      Clock.Prepared G (q i) f g N (j i) (Nat.sqrt (j i)) (Stage.portion ε (j i)) ∧
      ∀ {l : ℕ} (R : Word (q i).A l → ℕ), Clock.report (q i) R (F*l*j i) →
        Clock.FromRight (q i) (lab i) R (ε*l*j i) := by
    filter_upwards [grow.eventually test,grow.eventually timely,
      grow.eventually (u.exposed s),grow.eventually (copies_bound o hb)]
      with i tested h exposed copies
    have linear := (u.accounting f g marks h (hj i)).2.1
    exact u.clock f g marks r analytic inv (valid (j i)) (hj i) (hm i) cap short
      tested exposed.1 exposed.2 h copies linear
  refine ⟨id,strictMono_id,u.limit,6*C,pack,?_,?_⟩
  · exact Stage.three_rows (q := q) (lab := lab) (F := F) geom tol grow pe
      u.small cap.live (rows.mono fun _ h => h.1) (rows.mono fun _ h => h.2)
  · filter_upwards [grow.eventually timely,grow.eventually checks,
      grow.eventually (copies_bound o hb)] with i h pass copies
    obtain ⟨cut,linear, price⟩ := u.accounting f g marks h (hj i)
    exact ⟨cut,linear,price,pass (valid (j i)) (hj i) (hm i) h copies⟩

end CutOverlaps.History.Trial
