import CutOverlaps.HistoryTrialSample

/-! Cost and information for the same front and gate used in both tests. -/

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

local notation "b₁" => (u.B₀*(n:ℝ))
local notation "b₂" => (u.gateWidth*(n:ℝ))
local notation "Z" => ((Clock.Dial t j × (Bool × Fin u.J)) ×
    (Tail.Draw.A (main u.p n u.B₀)) × Gate.Records (component u.p n u.L₀) u.M u.J)
variable {C : ℝ}

theorem sum_width : b₁ + b₂ = u.width*(n:ℝ) := by
  rw [← add_mul]
  exact congrArg (fun x : ℝ => x*n) (Nat.cast_add u.B₀ u.gateWidth).symm

omit [NeZero s] in
theorem scale (h : u.Timely marks n C) (z : Z) :
    Pressure.loss G.family.system.scale (Stage.middle H₁ U z).value.val ≤ b₁+b₂+C :=
  Stage.scale_sum H₁ U D (fun i => (u.p.restart_cost n u.B₀ i).2) h.stage.small.high h.cost z

omit [NeZero s] in
theorem scale_linear (h : u.Timely marks n C) (z : Z) :
    Pressure.loss G.family.system.scale (Stage.middle H₁ U z).value.val ≤ u.reserve*n := by
  refine (u.scale marks h z).trans ?_
  rw [sum_width, reserve,add_mul,one_mul]
  exact add_le_add_right h.space _

omit [NeZero s] in
theorem side_cost (h : u.Timely marks n C) (i : Gate.Records (component u.p n u.L₀) u.M u.J) :
    ((U) i).cost ≤ ((u.gateWidth+1)*n:ℕ) := by
  refine (h.stage.small.high i).trans ?_
  rw [Nat.cast_mul (u.gateWidth+1) n,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add_right h.gate _

set_option maxHeartbeats 550000 in
theorem accounting (h : u.Timely marks n C) (hn : 0 < n) :
    (S).suffix = d ∧ (S).Linear n u.limit ∧
      ∃ w e : ℝ, (S).Priced n ε w (6*C) ∧ e*w ≤ ε*n ∧
        ((dimH K).toReal-e)*w ≤ Dictionary.price (S).ν id := by
  have part := (Stage.portion_size u.pos.le n).trans (add_le_add_right h.one _)
  have width : b₁+b₂+6*C ≤ u.reserve*n := by
    rw [sum_width,reserve,add_mul,one_mul]
    linarith only [h.sqrt,h.one,Real.sqrt_nonneg (n:ℝ)]
  have positive : 0 < b₁+b₂ := by
    rw [sum_width]
    exact mul_pos (Nat.cast_pos.mpr u.scheme.pos) (Nat.cast_pos.mpr hn)
  have slack : ((dimH K).toReal-u.a)*(b₁+b₂)+(0+0) ≤ ε*n := by
    rw [sum_width,← mul_assoc,zero_add,add_zero]
    exact mul_le_mul_of_nonneg_right u.slack (Nat.cast_nonneg n)
  refine Stage.accounting ρ γ ξ f g d marks P H₁ U
    (zero_le_one.trans h.one) part h.fixed (marker n) part h.bridge (u.scale marks h)
    width h.sqrt ι (dimH K).toReal positive slack ?_ ?_
  · rw [sub_sub_cancel,sub_zero]
    exact u.p.restart_info u.nn n u.B₀
  · rw [sub_sub_cancel,sub_zero]
    exact h.stage.small.price

end Plan

end CutOverlaps.History.Trial
