import CutOverlaps.HistoryTailBefore
import CutOverlaps.PacketGainStagePacket
import CutOverlaps.HistoryTailShuffle

/-! Reorder the actual marker/clock/middle/old/target record. The
unprescribed exterior cost is independent of the gate alphabet. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c e : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {C L N : ℕ} {θ β : ℝ} {q : Source K}

open Cylinder
open PacketGain.Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]
variable {s t j : ℕ} [NeZero s] {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype I] [Nonempty I] [Nonempty Y] [Nonempty Γ]
    (ξ : Measure I) [IsProbabilityMeasure ξ] (f g : σ) (d : Piece G)
    (marks : Fin s → Piece G) (link : I → Piece G) (front : Y → Piece G) (J : Γ → Piece G)
    {o : Source K} (r : Original G o) {R B R₀ E : ℕ}

local notation "N₀" => PacketGain.Stage.packet ρ γ ξ f g d marks link front J t j
variable {w : LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (invar : Invariant G K) (law : G.family.system.Target n w)
    (hn : 0 < n) (hm : 0 < m)
local notation "Q" => ThreeSegment.draw N₀ r analytic invar law hn hm
local notation "O" => ThreeSegment.original N₀ r analytic invar law hn hm

theorem packet_shape (i : Tickets s) (u : Clock.Dial t j × I) (z : Y × Γ)
    (v : Word o.A m) (x : Scale.Support G.family.system n) :
    (O).piece (((i,u,z),v),x) =
      (before f g d marks link i u x).join
        (((front z.1).join (J z.2)).join (tailPiece d marks r (i.2.2,v))) := by
  change (ThreeSegment.render N₀ r (i,u,z) v x) = _
  simp only [PacketGain.Stage.packet,Cylinder.three,ThreeSegment.render,
    Cylinder.outer,Cylinder.strip,PacketGain.Stage.middle,before,tailPiece,Piece.join_assoc]

theorem realize_packet (core : Batch D n k a c (ρ.prod γ) (fun z => (front z.1).join (J z.2)))
    (early : t ≤ n) (late : j ≤ n) (cut : d.length ≤ n)
    (fixed : ∀ i, (marks i).length ≤ n) (bridge : ∀ i, (link i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ R₀) (copies : m ≤ B*n)
    (first : 9 ≤ R) (last : 4+B*R₀ ≤ R) (outer : Exterior G R E)
    (bound : 2*E+2 ≤ C) (fee : toll D ≤ n) (rest : c ≤ n) :
    Realization D O n k C a := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  letI := ThreeSegment.row_prob o m
  let P := fun (i : Tickets s) (u : Clock.Dial t j × I) (_ : Word o.A m) x => before f g d marks link i u
    (x : Scale.Support G.family.system n)
  let F := fun (i : Tickets s) (_ : Clock.Dial t j × I) (v : Word o.A m)
    (_ : Scale.Support G.family.system n) => tailPiece d marks r (i.2.2,v)
  have first_fee i u v x : charge D (P i u v x) ≤ E*n :=
    outer.charge fee _ ((before_length f g d marks link early late cut fixed bridge i u x).trans
      (Nat.mul_le_mul_right _ first))
  have last_fee i u v x : charge D (F i u v x) ≤ E*n :=
    outer.charge fee _ (tail_length d marks r (i.2.2,v) cut fixed short copies last)
  have ok := core.middle (ν := ticket s) (μ := (Clock.dialLaw t j).prod ξ)
    (ρ := Clock.row o m) (τ := targetLaw law) P F (O).piece
    (packet_shape ρ γ ξ f g d marks link front J r analytic invar law hn hm)
    first_fee last_fee
  apply Batch.realize (r := O) ok
  have up : 2*(E:ℝ)+2 ≤ C := by exact_mod_cast bound
  linarith only [fee,rest,mul_le_mul_of_nonneg_right up (Nat.cast_nonneg n)]

end CutOverlaps.History.Tail
