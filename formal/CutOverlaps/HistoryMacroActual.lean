import CutOverlaps.HistoryMacroStage
import CutOverlaps.HistoryMacroSupply

/-! Full repeated gate on the same Stage.packet used by the
information estimates. No unspecified draw or law remains. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

open Cylinder
open PacketGain.Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] [NeZero J] [Nonempty Y] [Nonempty Γ]
    (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (L : Bool → Piece G) (T : Fin J → Piece G) (front : Y → Piece G) (gate : Γ → Piece G)
    {o : Source K} (r : Original G o)

local notation "N₀" => PacketGain.Stage.packet ρ γ (selector J) f g d marks (Gate.link L T) front gate t j
variable {w : LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (invar : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.draw N₀ r analytic invar law hn hm
local notation "O" => ThreeSegment.original N₀ r analytic invar law hn hm


variable {B R R₀ E C F : ℕ} {η : ℝ}

set_option maxHeartbeats 700000 in
theorem actual (active : 0 < M) (pos : 0 ≤ δ) (err : 0 ≤ ε)
    (core : Profile.Good D J δ (k*n) n n (ρ.prod γ) (fun z => (front z.1).join (gate z.2)))
    (early : t ≤ n) (late : j ≤ n) (cut : d.length ≤ n)
    (fixed : ∀ i, (marks i).length ≤ n) (bridge : ∀ i, (Gate.link L T i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ R₀) (copies : m ≤ B*n)
    (first : 9 ≤ R) (last : 4+B*R₀ ≤ R) (outer : Exterior G R E)
    (bound : 2*E+2 ≤ C) (fee : toll D ≤ n)
    (small : C ≤ k) (rate : 12*C*δ ≤ ε*k) (long : 1 ≤ F) (wide : 4*δ ≤ ε*F)
    (precise : ∀ N ≥ n, Gate.Precise D M N)
    (gain : ∀ N ≥ n, Gate.Gain L T M N δ ε η) :
    Supply O (k*n) F (10*M) (20*M) η := by
  have shape := stage_cut ρ γ f g d marks L T front gate r (t := t) (j := j)
    analytic invar law hn hm
  have h := Profile.packet_profile ρ γ (selector J) f g d marks (Gate.link L T)
    front gate r analytic invar law hn hm pos core early late cut fixed bridge short
    copies first last outer bound fee
  have hk : 0 < k := by omega
  have width := Nat.le_mul_of_pos_left n hk
  have turn : 12*((C*n:ℕ):ℝ)*δ ≤ ε*((k*n:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n)]
  exact shape.supply active pos err h (Nat.mul_pos hk hn) (Nat.mul_le_mul_right n small)
    turn long wide (fun N le => precise N (width.trans le)) (fun N le => gain N (width.trans le))

end CutOverlaps.History.Macro
