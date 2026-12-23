import CutOverlaps.PacketGainReuseLaw
import CutOverlaps.PacketGainChargesDirect

/-! The bridge consists of a separated product between two
short original pieces. Its price is controlled by the true
forward scale of this product, not the length of its spelling. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => s.draw r analytic h law hn hm
local notation "U" => s.target r analytic h law hn hm
local notation "E" => s.extras r analytic h law hn hm
local notation "V" => s.copies r analytic h law hn hm
local notation "T" => (fun a : (Q).A => (E a,V a))

def Priced (n : ℕ) (θ width C : ℝ) : Prop :=
  (s.k:ℝ) ≤ θ*n+C ∧
    (∀ e, ((s.outer e).length:ℝ) ≤ 2*θ*n + Real.sqrt n + C) ∧
    (∀ e, ∃ x y z : Piece G, s.bridge e = x.join (y.join z) ∧
      (x.length:ℝ)+z.length ≤ 3*θ*n+C ∧
      Pressure.loss G.family.system.scale y.value.val ≤ width+C)

variable {θ width C τ : ℝ}

theorem bridge_price (cost : s.Priced n θ width C)
    (D : Distortion.Data G.map Line.segment) (e : s.E) :
    Charge (s.bridge e).act
      ((3*θ*n+C)*symbolCost G + width+C + Pressure.bits D.maximum) := by
  obtain ⟨x,y,z,shape,len,rate⟩ := cost.2.2 e
  rw [shape]
  have low : 0 ≤ symbolCost G := generator_cost_nn G
  refine ((raw_charge x.value.property).comp
    ((word_scale D y.value.property).comp (raw_charge z.value.property))).weaken ?_
  have term := mul_le_mul_of_nonneg_right len low
  unfold symbolCost at *
  linarith only [term,rate]

theorem total_price (cost : s.Priced n θ width C)
    (D : Distortion.Data G.map Line.segment) (D₀ : Distortion.Data o.f Line.segment)
    (small : (Real.sqrt n+4*C)*symbolCost G +
      (C + 2*Pressure.bits D.maximum + Pressure.bits D₀.maximum) ≤ τ*n)
    (a : (Q).A) (x : unitInterval) (y : unitInterval) :
    Source.loss ((Q).f a) x ≤ Pressure.loss G.family.system.scale (U a).val +
      Source.loss (product o.f (V a)) y +
        (width+7*θ*n*(-Pressure.bits G.family.system.lo)+τ*n) := by
  have low : 0 ≤ symbolCost G := generator_cost_nn G
  have left (e : s.E) : Charge (s.outer e).act
      ((2*θ*n+Real.sqrt n+C)*symbolCost G) :=
    (raw_charge (s.outer e).value.property).weaken
      (mul_le_mul_of_nonneg_right (cost.2.1 e) low)
  have claim := (s.frame r analytic h law hn hm).charge D D₀ left
    (s.bridge_price cost D) a x y
  refine claim.trans (add_le_add le_rfl ?_)
  change _ ≤ width+7*θ*n*symbolCost G+τ*n
  linarith only [mul_le_mul_of_nonneg_right cost.1 low,small]

end ThreeSegment
end DistinctPressure.PacketGain
