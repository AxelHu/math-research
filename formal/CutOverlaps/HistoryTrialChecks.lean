import CutOverlaps.HistoryTrialCost

/-! Both posterior tests for the identical trial law, including the
uniform list for the final record and the repeated long-row gate. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Trial
open Cells Phase Tail Assembly
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ} {K : Set unitInterval}
    {A B J₀ n m : ℕ} {ε ζ κ : ℝ} {D : Distortion.Data G.map Line.segment}


namespace Plan
variable (u : Plan D K A B J₀ ε)
    {s : ℕ} [NeZero s] (f g : σ) (marks : Fin s → Piece G)

local notation "ρ" => Tail.Draw.ν (main u.p n u.B₀)
local notation "γ" => sideLaw u.p n u.L₀ u.M u.J
local notation "H₁" => front u.p n u.B₀
local notation "U" => side u.p u.L u.T n u.L₀ u.M
local notation "ξ" => Macro.selector u.J
local notation "P" => Gate.link u.L u.T
local notation "ι" => Gate.idx (component u.p n u.L₀) u.M u.J
local notation "ℓ" => Gate.seen (component u.p n u.L₀) u.M u.J
local notation "d" => Cylinder.anchor G f (Stage.portion ε n)
local notation "S" => u.sample f g marks n
local notation "t" => Nat.sqrt n
local notation "j" => Stage.portion ε n


variable {c F N b : ℕ} {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K)

set_option maxHeartbeats 1500000 in
theorem checks {S₀ : SlotLaw G} (tpl : SlotLaw.Template S₀ o r)
    (guards : SlotLaw.Guards S₀ analytic inv κ)
    (short : ∀ i, (r.piece i).length ≤ A) (start : u.firstScale ≤ c)
    (hz : 0 < ζ) (tiny : ζ < 1/20) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {w : LipEnd unitInterval → ℝ} {C : ℝ}
      (law : G.family.system.Target n w) (hn : 0 < n) (hm : 0 < m),
      u.Timely marks n C → m ≤ B*n →
      (u.sample f g marks n).middleChecks r analytic inv law hn hm c J₀ ε ∧
      (u.sample f g marks n).slotChecks r analytic inv law hn hm tpl κ ε ζ := by
  let acc := relax u.acc u.pos u.small
  have mid := Stage.middle_costs D acc u.long u.cap (u.gateWidth+1)
    (Stage.restart_length G u.B₀)
  have sizes := LongRow.sizes D u.acc u.scheme u.pos hz tiny u.C u.F (20*u.M)
  filter_upwards [u.stopped,u.lists,mid,sizes,
    guards (LongRow.row_length G u.width u.C) ζ hz] with n stopped lists price size guard
  intro m w C law hn hm h copies
  have fixed : ∀ i, (marks i).length ≤ n :=
    fun i => Nat.cast_le.mp ((h.fixed i).trans h.space)
  have cross : ∀ i, (Gate.link u.L u.T i).length ≤ n :=
    fun i => Nat.cast_le.mp ((h.bridge i).trans h.space)
  have early := Nat.sqrt_le_self n
  have late := Stage.portion_le u.small n
  let cut := Cylinder.anchor G f (Stage.portion ε n)
  obtain ⟨body,uniform,gate⟩ :=
    Assembly.inputs u.p u.L u.T f g cut marks r analytic inv law hn hm h.stage
      u.active u.live.le u.good.le early late late fixed cross short copies
      u.first u.last u.outer u.bound u.paid u.rate u.deep u.wide lists
  have safe := guard (u.sample f g marks n) r law hn hm tpl late
    (fun i => LongRow.length_of_high _ (body.high i))
  constructor
  · exact Stage.actual_middle D acc u.p (sideLaw u.p n u.L₀ u.M u.J)
      (Macro.selector u.J) f g cut marks (Gate.link u.L u.T)
      (side u.p u.L u.T n u.L₀ u.M) r analytic inv law hn hm
      (price c start) stopped uniform short copies u.last (Nat.mul_le_mul_right n u.large)
      (u.side_cost marks h) h.stage.small.thin h.stage.small.rich
      early late late fixed cross
  · exact ThreeSegment.slot_check_of_tests (u.sample f g marks n) r analytic inv law
      hn hm tpl D u.acc u.scheme u.pos u.small hz size body uniform gate safe

end Plan

end CutOverlaps.History.Trial
