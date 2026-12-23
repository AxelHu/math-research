import CutOverlaps.HistoryTrialSizes

/-! Choose the complete law and its simultaneous error budget.
The two scales and the separated alphabet are independent of n. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}

set_option maxHeartbeats 800000 in
theorem choose_plan (D : Distortion.Data G.map Line.segment)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (compact : IsCompact K) (live : K.Nonempty) (pre : G.family.system.Preimages K)
    (hd : 0 < (dimH K).toReal) (thin : (dimH K).toReal < 1)
    (gain : Gate.Available G) (A B J₀ : ℕ) (pos : 0 < ε) (small : ε ≤ 1) :
    Nonempty (Plan D K A B J₀ ε) := by
  let R := max 9 (4+B*A)
  obtain ⟨E,outer⟩ := (Tail.exterior G R).exists
  let C := 2*E+2
  have le : E ≤ C := by unfold C; omega
  have covers : Exterior G R C :=
    ⟨outer.pos.trans le,outer.cost.trans (Nat.cast_le.mpr le),outer.price.trans le⟩
  let d := (dimH K).toReal
  obtain ⟨θ,wide,upper⟩ := exists_between thin
  obtain ⟨acc⟩ := Probe.accuracy (show 0 < ε/10 from by positivity)
    (by linarith only [small]) upper
  obtain ⟨err,he,M,hm,available⟩ := gain (d/2) acc.η (half_pos hd) acc.entropy
  obtain ⟨B₀,_,restart⟩ := Localization.ready analytic J₀ (half_pos hd)
  obtain ⟨H,space⟩ := (Tail.room C hd.le wide acc.beta).exists
  obtain ⟨L₀,long,large,cap,paid,full,rate,⟨scheme⟩⟩ :=
    choose_scale (δ := d/2) analytic hd pos acc he B₀ C H M hm
  obtain ⟨F,deep,budget⟩ := ((eventually_ge_atTop 1).and (cover he (4*(d/2)))).exists
  obtain ⟨a,high,below,slack⟩ := choose_rate hd pos _ scheme.pos
  have nn := ((half_pos hd).trans high).le
  obtain ⟨p,_⟩ := Tail.alphabet D compact live pre (Or.inr below)
  have stopped := Stage.stopped D p restart high.le (below.trans thin).le
  have lists := Tail.uniform D compact live thin.le covers space full nn below.le
    (slack.trans small)
  obtain ⟨J,ready,L,T,gates⟩ :=
    ((Profile.ready p analytic (half_pos hd).le high).and available).exists
  letI : NeZero J := ⟨(show 0 < J from ready.positive).ne'⟩
  obtain ⟨b₀,link⟩ := link_bound D L T
  have prepared := Assembly.prepare p L T analytic ready he.le link hm long gates B₀
  exact ⟨{ pos := pos
           small := small
           θ := θ
           acc := acc
           B₀ := B₀
           H := H
           L₀ := L₀
           M := M
           J := J
           F := F
           R := R
           E := E
           C := C
           b₀ := b₀
           δ := d/2
           err := err
           a := a
           p := p
           L := L
           T := T
           scheme := scheme
           live := half_pos hd
           good := he
           active := hm
           long := long
           large := large
           cap := cap
           first := le_max_left _ _
           last := le_max_right _ _
           outer := outer
           bound := le_rfl
           paid := paid
           rate := rate
           deep := deep
           wide := budget
           nn := nn
           slack := slack
           stopped := stopped
           prepared := prepared
           lists := lists }⟩

end CutOverlaps.History.Trial
