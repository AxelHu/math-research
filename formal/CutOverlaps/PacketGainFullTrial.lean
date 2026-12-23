import CutOverlaps.PacketGainFullPower

/-! Every whole-row test can be made on the actual process.
The discarded prefix length does not depend on which
template or target is sampled. -/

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

set_option maxHeartbeats 650000 in
theorem terminal (ext : Extend G s) (sch : Schedule chart 0 δ P 0 U v B)
    (live : 0 < ε) (tiny : ε ≤ 1) (hz : 0 < ζ) (long : 0 < L)
    (wide : B ≤ ε/4*W) (cost : (M:ℝ)*L ≤ ε/2*W) (pos : 0 < W)
    (inv : ∀ a, put (g a) (u a) = a) (tag : q.Sensitive g u)
    (card : (Fintype.card X:ℝ) ≤ A)
    (size : Sized chart d a v W E F V R₀ L n k x ζ)
    (low : ∀ i, W*(n:ℝ) ≤ (r.piece i).cost)
    (short : ∀ i, (r.piece i).length ≤ R₀*n)
    (uniform : History.Tail.Uniform G q n H E J θ a.β) (early : H ≤ L)
    (gate : History.Macro.Supply r (W*n) F M V a.η) :
    ∃ l : ℕ, (l:ℝ) ≤ ε*k ∧
      Observes q.paths (words q.A k) out
        ((q.later k l).pair (q.atScale time₀)) coarse (q.targets u k) ε 6 := by
  obtain ⟨j,count,label,bill,thin,rich⟩ := gate N (enough_scale n k long size.ample)
  obtain ⟨few,many,spent⟩ := extra_count live tiny wide cost size.long pos size.many count
  have lane : H*n ≤ N := (Nat.mul_le_mul_right _ early).trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ size.live))

  obtain ⟨lists⟩ := uniform.base N lane
  have bound := size.budget (Fintype.card (Row X k)) Fintype.card_pos
    ((array_card card _).trans (row_cap G n k))
  have fee (z : Word q.A j) : (r.row z).cost ≤ (↑(V*L*(n*k):ℕ):ℝ) := by
    rw [Nat.mul_assoc,Nat.cast_mul]
    exact bill z
  have max : 2 ≤ 2*d.maximum := by linarith only [d.large]
  have base : 0 < P := Nat.cast_pos.mpr G.family.system.nonempty.card_pos
  have nn : 0 ≤ (2:ℝ)*R₀*symbolCost G*(n*k:ℕ) :=
    mul_nonneg (mul_nonneg (by positivity) (generator_cost_nn G)) (Nat.cast_nonneg _)
  exact ⟨_,spent,trial r put g u d a ext sch inv tag (pow_pos base n) card (row_cap G n k)
    (Nat.mul_pos size.long size.live) hz size.wide nn max le_rfl size.sat
    (long_enough r low many) (row_power d a size uniform) fee thin bound rich lists
    (width r put g u short few)⟩

end LongRow
end DistinctPressure.PacketGain
