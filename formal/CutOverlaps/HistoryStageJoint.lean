import CutOverlaps.HistoryStageFair
import CutOverlaps.HistoryStageTriple
import CutOverlaps.PacketGainReuseLaw

/-! The three indices stay uniform when testing their respective
records. The complete old row and target also have the independent
marginals required by the reverse chain rule. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}
variable {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z] [Nonempty Z]
variable [NeZero s] {n : ℕ} {o : Source K} (r : Original G o)
    (ν : Measure Z) [IsProbabilityMeasure ν] (a : Piece G)
    (B : Fin s → Piece G) (A L M : Z → Piece G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
    (law : G.family.system.Target n w) (hn : 0 < n) (hm : 0 < m)

local notation "S" => three ν a B A L M
local notation "Q" => ThreeSegment.draw S r analytic h law hn hm
local notation "U" => ThreeSegment.target S r analytic h law hn hm
local notation "R" => ThreeSegment.copies S r analytic h law hn hm
local notation "Y" => ThreeSegment.extras S r analytic h law hn hm
local notation "O" => ThreeSegment.original S r analytic h law hn hm
local notation "Z₀" => fun x : Source.A Q => Prod.snd (Y x)
local notation "J₀" => fun x : Source.A Q => Prod.fst (Y x)
open Dictionary Cells

theorem fresh_front :
    Route.Uniform (Q).ν (fun u => ((J₀) u).1) (fun u => ((),U u)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := Route.row_prob o m
  exact ((((fair₁ s).left ν).left (Clock.row o m)).left (targetLaw law)).map
    (fun u => ((),u.2))

theorem fresh_middle (p : Z → X) :
    Route.Uniform (Q).ν (fun u => ((J₀) u).2.1) (fun u => (p ((Z₀) u),(Z₀) u)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := Route.row_prob o m
  exact ((((fair₂ s).left ν).left (Clock.row o m)).left (targetLaw law)).map
    (fun u => (p u.1.1.2,u.1.1.2))

theorem fresh_old :
    Route.Uniform (Q).ν (fun u => ((J₀) u).2.2) (fun u => ((),R u)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := Route.row_prob o m
  exact ((((fair₃ s).left ν).left (Clock.row o m)).left (targetLaw law)).map
    (fun u => ((),u.1.2))

theorem fresh_target :
    Separate (Q).ν (label U) ((label Y).pair (label R)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := Route.row_prob o m
  apply flip
  exact independent_reads
    (show MeasurePreserving id (Q).ν (((S).ν.prod (Clock.row o m)).prod (targetLaw law))
      from MeasurePreserving.id _)
    ((label (Prod.fst : (S).E × Word o.A m → (S).E)).pair (label Prod.snd))
    (label id)

theorem fresh_row : Separate (Q).ν (label R) (label Y) := by
  letI := Route.row_prob o m
  apply flip
  exact independent_reads ((S).joint r analytic h law hn hm) (label id) (label id)

end CutOverlaps.History.Cylinder
