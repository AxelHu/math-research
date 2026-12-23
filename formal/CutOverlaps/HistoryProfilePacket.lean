import CutOverlaps.HistoryProfileCore

/-! Full words: condition on the auxiliary draws first and use the
uniform estimate on the remaining independent middle draw. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {h₀ C : ℕ}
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

theorem packet_profile (pos : 0 ≤ δ) (core : Good D h₀ δ (k*n) n n (ρ.prod γ) (fun z => (front z.1).join (J z.2)))
    (early : t ≤ n) (late : j ≤ n) (cut : d.length ≤ n)
    (fixed : ∀ i, (marks i).length ≤ n) (bridge : ∀ i, (link i).length ≤ n)
    (short : ∀ i, (r.piece i).length ≤ R₀) (copies : m ≤ B*n)
    (first : 9 ≤ R) (last : 4+B*R₀ ≤ R) (outer : Exterior G R E)
    (bound : 2*E+2 ≤ C) (fee : toll D ≤ n) :
    Good D h₀ δ (k*n) (C*n) (C*n) (Q).ν (O).piece := by
  letI : MeasurableSpace (Scale.Support G.family.system n) := ⊤
  letI : MeasurableSingletonClass (Scale.Support G.family.system n) := ⟨fun _ => trivial⟩
  letI := ThreeSegment.row_prob o m
  let P := fun (i : Tickets s) (u : Clock.Dial t j × I) (_ : Word o.A m) x => before f g d marks link i u
    (x : Scale.Support G.family.system n)
  let F := fun (i : Tickets s) (_ : Clock.Dial t j × I) (v : Word o.A m)
    (_ : Scale.Support G.family.system n) => tailPiece d marks r (i.2.2,v)
  have first_fee i u v x : Tail.charge D (P i u v x) ≤ ((E*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact outer.charge fee _ ((before_length f g d marks link early late cut fixed bridge i u x).trans
      (Nat.mul_le_mul_right _ first))
  have last_fee i u v x : Tail.charge D (F i u v x) ≤ ((E*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact outer.charge fee _ (tail_length d marks r (i.2.2,v) cut fixed short copies last)
  have ok := core.middle (ν := ticket s) (μ := (Clock.dialLaw t j).prod ξ)
    (ρ := Clock.row o m) (τ := targetLaw law) pos P F (O).piece
    (packet_shape ρ γ ξ f g d marks link front J r analytic invar law hn hm)
    first_fee last_fee
  have cap := Nat.mul_le_mul_right n bound
  rw [Nat.add_mul,Nat.mul_assoc] at cap
  exact ok.weaken pos (by omega) (by omega)

end CutOverlaps.History.Profile
