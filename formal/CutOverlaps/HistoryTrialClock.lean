import CutOverlaps.HistoryTrialCost
import CutOverlaps.HistoryTrialCapacity

/-! The public selector and the right-to-left recovery test fit in
the same row budget. -/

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


variable {c F N b : ℕ} {o : Source K} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (inv : Invariant G K)

variable {w : LipEnd unitInterval → ℝ} {C : ℝ} (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.draw S r analytic inv law hn hm
local notation "LABEL" => ThreeSegment.packetLabel S r analytic inv law hn hm c
local notation "DIAL" => Clock.Dial (Nat.sqrt n) (Stage.portion ε n)

set_option maxHeartbeats 900000 in
theorem clock (bound : u.Capacity o b N) (short : ∀ i, (r.piece i).length ≤ A)
    (test : Cylinder.ThreeTests r analytic d marks n c b B N F (recordCost G ε b) ε)
    (fixed : Cylinder.count (Cylinder.Tickets s) ≤ n)
    (small : Cylinder.count ((DIAL × (Bool × Fin u.J)) × Gate.Index u.M u.J) ≤ ε/4*n)
    (h : u.Timely marks n C) (copies : m ≤ B*n) (linear : (S).Linear n u.limit) :
    Clock.Prepared G Q f g N n (Nat.sqrt n) (Stage.portion ε n) ∧
    ∀ {l : ℕ} (R : Word (Q).A l → ℕ), Clock.report Q R (F*l*n) →
      Clock.FromRight Q LABEL R (ε*l*n) := by
  have apart := u.p.restart_disjoint n u.B₀
  have cut : ((d).length:ℝ) ≤ 1*n := by
    rw [one_mul]
    exact Nat.cast_le.mpr (Stage.portion_le u.small n)
  constructor
  · exact Stage.triple_prepared ρ γ ξ f g d marks P H₁ U r analytic inv law hn hm
      ι fixed small apart h.stage.small.apart cut (u.scale_linear marks h)
      linear short copies bound.mid bound.total bound.budget
  · intro l R report
    exact Stage.recovered ρ γ ξ f g d marks P H₁ U r analytic inv law hn hm
      ι test small apart h.stage.small.apart cut (u.scale_linear marks h)
      linear short copies bound.head bound.mid bound.old bound.total R report

omit [NeZero s] in
theorem exposed (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, Cylinder.count (Cylinder.Tickets s) ≤ n ∧
      Cylinder.count (((Clock.Dial (Nat.sqrt n) (Stage.portion ε n)) × (Bool × Fin u.J)) ×
        Gate.Index u.M u.J) ≤ ε/4*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Cylinder.count (Cylinder.Tickets s))),
    Stage.exposed_count u.pos (Bool × Fin u.J) (Gate.Index u.M u.J)] with n fixed small
  exact ⟨fixed,small _ (Nat.sqrt_le_self n) _ (Stage.portion_le u.small n)⟩

end Plan

end CutOverlaps.History.Trial
