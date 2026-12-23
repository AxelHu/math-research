import CutOverlaps.HistoryStageDraw

/-! The three factors are in outermost-first order. In particular
the middle suffix uses exactly two copies of the anchor at its
boundary, including the one in the middle segment itself. -/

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
variable (e : Tickets s × Z) (v : Word o.A m) (x : Scale.Support G.family.system n)

theorem first_slot :
    Split ((S).render r e v x) (A e.2) (strip a (B e.1.1) ⟨n,x⟩)
      (((S).bridge e).join ((r.row v).join a)) := by
  refine ⟨?_,fun _ => rfl⟩
  simp only [ThreeSegment.render_length,three,outer,strip,Piece.join,Nat.add_assoc]

def beforeMiddle (a : Piece G) (B : Fin s → Piece G) (A L : Z → Piece G)
    (e : Tickets s × Z) (x : Scale.Support G.family.system n) :=
  ((A e.2).join (strip a (B e.1.1) ⟨n,x⟩)).join (L e.2)

theorem middle_slot :
    Split ((S).render r e v x) (beforeMiddle a B A L e x)
      (strip a (B e.1.2.1) (M e.2)) (strip a (B e.1.2.2) (r.row v)) := by
  refine ⟨?_,fun _ => rfl⟩
  simp only [ThreeSegment.render_length,three,beforeMiddle,outer,strip,Piece.join,Nat.add_assoc]

theorem old_slot :
    Split ((S).render r e v x)
      ((beforeMiddle a B A L e x).join (strip a (B e.1.2.1) (M e.2)))
      (strip a (B e.1.2.2) (r.row v)) (Piece.empty G) := by
  refine ⟨?_,fun _ => rfl⟩
  simp only [ThreeSegment.render_length,three,beforeMiddle,outer,strip,Piece.join,Piece.empty,
    Nat.add_assoc,Nat.add_zero]

end CutOverlaps.History.Cylinder
