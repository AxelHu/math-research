import CutOverlaps.PacketGainFullSize
import CutOverlaps.HistoryMacro
import CutOverlaps.HistoryTailUniform

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

variable {q : Source K} (r : Original G q) (put : D → X → q.A)
    (g : q.A → D) (u : q.A → X)
    {R x : ℝ} {h : Word D k}
local notation "FX" => (q.coarseRow g u k R x)
local notation "FH" => (Cells.pair FX (q.later k l))


open Localization
variable [MetricSpace X] [Fintype X] [Nonempty X] {ε θ ζ s : ℝ}
    {B E F L U P₀ v W V M J R₀ H : ℕ} {chart : Charts s}
    (d : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

local notation "P" => (G.family.system.letters.card:ℝ)
local notation "A" => (P^n)
local notation "δ" => (ENNReal.toReal (dimH K)/2)
local notation "N" => (L*(n*k))
local notation "θ₀" => ((2+ζ)*x)
local notation "time₀" => ((2+5*ζ)*x)
local notation "out" => (q.actual (k := k) g u (report r put (A^k) θ₀))
local notation "coarse" => (q.coarseRow g u k A x)

theorem row_power (size : Sized chart d a v W E F V R₀ L n k x ζ)
    (uniform : History.Tail.Uniform G q n H E J θ a.β) :
    ∀ z, q.seedLaw.real {y | (y:ℝ) ∈ Icc z (z+period (U*(n*k)))} ≤
      (2:ℝ)^(-δ*(↑(U*(n*k):ℕ):ℝ)+2*(↑(n*k:ℕ):ℝ)) := by
  intro z
  refine (uniform.power _ z).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have le : 4*(E:ℝ) ≤ k := by exact_mod_cast size.law
  rw [neg_div,show (↑(n*k:ℕ):ℝ) = n*k by norm_cast]
  linarith only [mul_le_mul_of_nonneg_right le (Nat.cast_nonneg n)]

omit [MetricSpace X] [Fintype X] [Nonempty X] in
theorem width (short : ∀ i, (r.piece i).length ≤ R₀*n)
    (few : l ≤ k) (w : Path q.A) :
    tolerance ((2:ℝ)*R₀*symbolCost G*(n*k:ℕ)) ≤
      (candidate r put g k l w (q.targets u k w)).width := by
  rw [show (2:ℝ)*R₀*symbolCost G*(n*k:ℕ) = ↑(2*R₀*(n*k):ℕ) * symbolCost G by
    push_cast; ring]
  exact candidate_width r put g short few _ _

end LongRow
end DistinctPressure.PacketGain
