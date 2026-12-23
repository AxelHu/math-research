import CutOverlaps.HistoryMacroCut

/-! The cut at the external selector of the prescribed three-segment
packet. The two sides use disjoint sets of independent coordinates. -/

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


def stage_cut : Cut O L T := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI : Nonempty (Scale.Support G.family.system n) := Scale.support_nonempty _ _
  letI := ThreeSegment.row_prob o m
  refine {
    X := (Fin s × Clock.Dial t j) × Scale.Support G.family.system n
    μ := ((Cylinder.coin s).prod (Clock.dialLaw t j)).prod (targetLaw law)
    Z := (Fin s × Fin s) × (Y × Γ) × Word o.A m
    ν := ((Cylinder.coin s).prod (Cylinder.coin s)).prod ((ρ.prod γ).prod (Clock.row o m))
    first := fun a => (Clock.dial G f g t j a.1.2).join
      (d.join ((marks a.1.1).join ((Piece.mk n a.2).join d)))
    last := fun z => d.join ((marks z.1.1).join
      (((front z.2.1.1).join (gate z.2.1.2)).join (tailPiece d marks r (z.1.2,z.2.2))))
    put := {
      toFun := fun a => ((((a.1.1.1.1,a.2.1),(a.1.1.1.2,a.1.2),a.2.2.1),a.2.2.2),a.1.1.2)
      invFun := fun u => ((((u.1.1.1.1,u.1.1.2.1.1),u.2),u.1.1.2.1.2),
        u.1.1.1.2,u.1.1.2.2,u.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    weight := ?_
    shape := ?_ }
  · rintro ⟨⟨i,a⟩,x⟩ uv ⟨⟨b,c⟩,z,v⟩
    change ((((ticket s).prod (((Clock.dialLaw t j).prod (selector J)).prod
      (ρ.prod γ))).prod (Clock.row o m)).prod (targetLaw law)).real
      {((((i,b,c),(a,uv),z),v),x)} = _
    simp only [ticket,prod_weight]
    ring
  rintro ⟨⟨i,a⟩,x⟩ uv ⟨⟨b,c⟩,z,v⟩
  change (O).piece ((((i,b,c),(a,uv),z),v),x) = _
  rw [packet_shape]
  simp only [before,Piece.join_assoc]

end CutOverlaps.History.Macro
