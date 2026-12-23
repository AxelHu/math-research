import CutOverlaps.PacketGainStagePrice

/-! Bounds for the auxiliary part alone and for each actual
concatenated word. The coefficient H can be chosen before markers. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace ThreeSegment
variable {o : Source K} {w : LipEnd unitInterval → ℝ}
    (s : ThreeSegment G) (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)

theorem original_length {β C : ℝ} {H R : ℕ}
    (linear : s.Linear n C) (short : ∀ a, (r.piece a).length ≤ R)
    (copies : (m:ℝ) ≤ β*n) (budget : C + β*R ≤ H)
    (u : (s.draw r analytic h law hn hm).A) :
    ((s.original r analytic h law hn hm).piece u).length ≤ H*n := by
  change (s.render r u.1.1 u.1.2 u.2).length ≤ _
  have old : ((r.row u.1.2).length:ℝ) ≤ (m:ℝ)*R := by
    exact_mod_cast r.row_length short u.1.2
  rw [s.render_length]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [linear u.1.1,old,mul_le_mul_of_nonneg_right copies (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n)]

end ThreeSegment

namespace Stage
variable {s : ℕ} [NeZero s] {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Z] [Nonempty Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (d : Piece G) (marks : Fin s → Piece G) (A L M : Z → Piece G)
    {θ η width C R : ℝ}
local notation "T" => CutOverlaps.History.Cylinder.three ν d marks A L M

theorem affordable (nn : 0 ≤ C) (short : (d.length:ℝ) ≤ θ*n+C)
    (fixed : ∀ i, ((marks i).length:ℝ) ≤ C)
    (clock : ∀ z, ((A z).length:ℝ) ≤ θ*n+Real.sqrt n+C)
    (link : ∀ z, ((L z).length:ℝ) ≤ C)
    (scale : ∀ z, Pressure.loss G.family.system.scale (M z).value.val ≤ width+C)
    (width_ok : width + 6*C ≤ R*n) (large : Real.sqrt n + 24*C ≤ n) :
    (T).Linear n (7*θ + 2 + R/(-Pressure.bits G.family.system.hi)) := by
  apply (priced ν d marks A L M nn short fixed clock link scale).linear width_ok
  linarith only [large]

end Stage
end DistinctPressure.PacketGain
