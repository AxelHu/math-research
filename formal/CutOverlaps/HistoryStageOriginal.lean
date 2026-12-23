import CutOverlaps.HistoryStageFair
import CutOverlaps.HistoryStagePosterior

/-! The one-slot clock draw, as a positive word of the original
system together with its complete record. -/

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
variable [NeZero s] {n : ℕ}
    (ν : Measure Z) [IsProbabilityMeasure ν] (a : Piece G)
    (B : Fin s → Piece G) (A : Z → Piece G)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) seg)
    (h : Invariant G K) {w : LipEnd unitInterval → ℝ}
    (law : G.family.system.Target n w) (hn : 0 < n)

local notation "S" => onePacket ν a B A
local notation "Q" => OneSegment.draw S analytic h law hn
local notation "U" => OneSegment.target S analytic h law hn

def original : Original G Q where
  piece z := encoded (A z.1.2) a (B z.1.1) ⟨n,z.2⟩
  positive _ := hn.trans_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  action z t := (S).action analytic h law hn z t

local notation "O" => original ν a B A analytic h law hn

theorem one_length (z : (Q).A) :
    ((O).piece z).length = (A z.1.2).length + a.length + (B z.1.1).length + n + a.length :=
  rfl

theorem one_short (limit : ∀ z j,
    (A z).length + a.length + (B j).length + n + a.length ≤ H*n) :
    ∀ u, ((O).piece u).length ≤ H*n := fun u => limit u.1.2 u.1.1

theorem one_fair :
    Route.Uniform (Q).ν (fun u => u.1.1) (fun u => ((),U u)) := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  exact (((fair_coin s).left ν).left (targetLaw law)).map (fun t => ((),t.2))

theorem one_slot (u : (Q).A) :
    Split ((O).piece u) (A u.1.2) (strip a (B u.1.1) ⟨n,U u⟩) (Piece.empty G) := by
  refine ⟨?_,fun _ => rfl⟩
  rw [one_length]
  change _ = (A u.1.2).length + (a.length + (B u.1.1).length + n + a.length) + 0
  omega

end CutOverlaps.History.Cylinder
