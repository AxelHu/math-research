import CutOverlaps.HistoryTrialPlan
import CutOverlaps.PacketGainStageCost
import CutOverlaps.PacketGainGuardRows

/-! The actual three-part law with a square-root first clock.
Only a fixed additive cost depends on the chosen labels. -/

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

abbrev sample (n : ℕ) : ThreeSegment G :=
  Stage.packet (main u.p n u.B₀).ν (sideLaw u.p n u.L₀ u.M u.J) ξ f g
    (Cylinder.anchor G f (Stage.portion ε n)) marks P
    (front u.p n u.B₀) (side u.p u.L u.T n u.L₀ u.M) (Nat.sqrt n) (Stage.portion ε n)

def reserve : ℝ := (u.width:ℝ) + 1

def limit : ℝ := 7*ε+2+u.reserve/(-Pressure.bits G.family.system.hi)

def fee : ℝ := u.B₀*(u.p.extra+toll D)+
  Gate.overhead u.p u.L₀ u.M u.b₀+Pressure.bits D.maximum

omit [NeZero s] in
theorem budget :
    ∃ C : ℝ, 1 ≤ C ∧ u.fee ≤ C ∧
      (∀ i, ((marks i).length:ℝ) ≤ C) ∧
      (∀ i, (((P) i).length:ℝ) ≤ C) := by
  let a := fun i => (marks i).length
  let b := fun i => ((P) i).length
  refine ⟨max (max 1 u.fee) (max (Finset.univ.sup a : ℕ) (Finset.univ.sup b : ℕ)),
    le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),?_,?_⟩
  · intro i
    exact le_max_of_le_right (le_max_of_le_left
      (Nat.cast_le.mpr (Finset.le_sup (f := a) (Finset.mem_univ i))))
  · intro i
    exact le_max_of_le_right (le_max_of_le_right
      (Nat.cast_le.mpr (Finset.le_sup (f := b) (Finset.mem_univ i))))

structure Timely (u : Plan D K A B J₀ ε) (marks : Fin s → Piece G) (n : ℕ) (C : ℝ) :
    Prop where
  one : 1 ≤ C
  cost : u.fee ≤ C
  fixed : ∀ i, ((marks i).length:ℝ) ≤ C
  bridge : ∀ i, ((Gate.link u.L u.T i).length:ℝ) ≤ C
  space : C ≤ n
  sqrt : Real.sqrt n + 24*C ≤ n
  gate : Gate.overhead u.p u.L₀ u.M u.b₀ ≤ n
  stage : Prepared u.p u.L u.T u.B₀ u.L₀ u.M n u.δ u.err u.acc.η u.b₀

omit [NeZero s] in
theorem timely : ∃ C : ℝ, ∀ᶠ n in atTop, u.Timely marks n C := by
  obtain ⟨C,one,cost,fixed,link⟩ := u.budget marks
  refine ⟨C,?_⟩
  filter_upwards [u.prepared,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (48*C)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (Gate.overhead u.p u.L₀ u.M u.b₀))] with n stage high gate
  refine ⟨one,cost,fixed,link,by linarith only [high,one],?_,gate,stage⟩
  have big : 4 ≤ (n:ℝ) := by linarith only [high,one]
  have lo : 0 ≤ (n:ℝ) := by positivity
  have short : Real.sqrt n ≤ (n:ℝ)/2 := by
    nlinarith only [Real.sq_sqrt lo,mul_le_mul_of_nonneg_right big lo,lo]
  linarith only [short,high]

theorem marker (n : ℕ) : (Nat.sqrt n:ℝ) ≤ Real.sqrt n := by
  apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
  rw [sq]
  exact_mod_cast Nat.sqrt_le n

end Plan

end CutOverlaps.History.Trial
