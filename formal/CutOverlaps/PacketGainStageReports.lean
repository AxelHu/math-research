import CutOverlaps.PacketGainStageCount
import CutOverlaps.PacketGainStageEntropy
import CutOverlaps.HistoryStageReuseReady

/-! Given marker tests, the full recorded three-piece word is
recoverable from a geometric report. All length and counting
assumptions here concern the constituent draws. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage
variable {s : ℕ} [NeZero s] {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Z] [Nonempty Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (d : Piece G) (marks : Fin s → Piece G) (A L M : Z → Piece G)
    {θ η width C R : ℝ}
local notation "T" => CutOverlaps.History.Cylinder.three ν d marks A L M
variable {o : Source K} {w : LipEnd unitInterval → ℝ} (r : Original G o)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.draw T r analytic h law hn hm
local notation "LABEL" => ThreeSegment.packetLabel T r analytic h law hn hm c

variable {X : Type} [Fintype X] [Nonempty X]
    {δ W D : ℝ} {H b F J R₀ l : ℕ} {V : Type}

theorem reports (p : Z → X)
    (test : ThreeTests r analytic d marks n c b J H F
      (δ/4+(1+letterCost G)*b) δ)
    (small : count X ≤ δ/4*n) (separate : DisjointClass M p)
    (cut : (d.length : ℝ) ≤ D*n)
    (scale : ∀ z, Pressure.loss G.family.system.scale (M z).value.val ≤ W*n)
    (linear : (T).Linear n C)
    (short : ∀ a, (r.piece a).length ≤ R₀) (copies : m ≤ J*n)
    (head : 1+D ≤ b) (mid : W/(-Pressure.bits G.family.system.hi) + D ≤ b)
    (old : (J:ℝ)*R₀ + D ≤ b) (total : C+(J:ℝ)*R₀ ≤ H)
    (P : Word (Q).A l → V) (report : Clock.report Q P (F*l*n)) :
    Clock.FromRight Q LABEL P (δ*l*n) := by
  have size : n+d.length ≤ b*n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [cut,mul_le_mul_of_nonneg_right head (Nat.cast_nonneg n)]
  have middle := middle_short d M scale cut mid
  have many : count Z ≤ (δ/4+(1+letterCost G)*b)*n := class_count d separate middle small
  have cmp : (m:ℝ) ≤ J*(n:ℝ) := by exact_mod_cast copies
  exact test ν A L M p small many size middle separate copies (old_short d r short cmp cut old)
    h law hn hm ((T).original_length r analytic h law hn hm linear short cmp total) P report

end Stage
end DistinctPressure.PacketGain
