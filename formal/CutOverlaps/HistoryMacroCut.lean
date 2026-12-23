import CutOverlaps.HistoryMacroRepeat

/-! An actual cut of a packet into independent prefix, selector and
suffix. Every public or hidden field is retained in the equivalence. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

abbrev selector (J : ℕ) := GroupGain.coin.prod (Cylinder.coin J)

structure Cut (r : Original G q) (L : Bool → Piece G) (T : Fin J → Piece G) where
  X : Type
  [mx : MeasurableSpace X]
  [sx : MeasurableSingletonClass X]
  [fx : Fintype X]
  [nx : Nonempty X]
  μ : Measure X
  [px : IsProbabilityMeasure μ]
  Z : Type
  [mz : MeasurableSpace Z]
  [sz : MeasurableSingletonClass Z]
  [fz : Fintype Z]
  [nz : Nonempty Z]
  ν : Measure Z
  [pz : IsProbabilityMeasure ν]
  first : X → Piece G
  last : Z → Piece G
  put : (X × Bool × Fin J) × Z ≃ q.A
  weight : ∀ x s z, q.ν.real {put ((x,s),z)} = μ.real {x} * (selector J).real {s} * ν.real {z}
  shape : ∀ x s z, r.piece (put ((x,s),z)) =
    (first x).join ((Gate.link L T s).join (last z))

attribute [instance] Cut.mx Cut.sx Cut.fx Cut.nx Cut.px Cut.mz Cut.sz Cut.fz Cut.nz Cut.pz

namespace Cut

variable {r : Original G q} {L : Bool → Piece G} {T : Fin J → Piece G}
    (s : Cut r L T)

abbrev Outer (p : ℕ) := Word q.A p × s.X
abbrev Inner (p : ℕ) := s.Z × Word q.A p

abbrev outerLaw (p : ℕ) := (Clock.row q p).prod s.μ
abbrev innerLaw (p : ℕ) := s.ν.prod (Clock.row q p)

def outer (p : ℕ) (u : s.Outer p) := (r.row u.1).join (s.first u.2)
def inner (p : ℕ) (w : s.Inner p) := (s.last w.1).join (r.row w.2)

theorem last_short [NeZero J] (h : Profile.Good D J δ n c c q.ν r.piece) (z : s.Z) :
    Tail.charge D (s.last z) ≤ ((n+c:ℕ):ℝ) := by
  let x : s.X := Classical.arbitrary _
  let i := (false,(0 : Fin J))
  have up := h.high (s.put ((x,i),z))
  rw [s.shape] at up
  rw [Nat.cast_add]
  unfold Tail.charge at *
  linarith only [up,cost_nn (s.first x),cost_nn (Gate.link L T i),
    Piece.cost_lower (s.first x) ((Gate.link L T i).join (s.last z)),
    Piece.cost_lower (Gate.link L T i) (s.last z)]

theorem inner_profile [NeZero J] (pos : 0 ≤ δ)
    (h : Profile.Good D J δ n c c q.ν r.piece) (p : ℕ) (hp : 0 < p)
    (le : N ≤ p*n) (y : unitInterval) :
    Profile.deficit ((s.innerLaw p).map (fun w => (s.inner p w).act y)) N J δ ≤
      ((n+c+p*(2*c):ℕ):ℝ) * (δ*J) := by
  letI := ThreeSegment.row_prob q p
  have pre : Profile.Good D J δ 0 (n+c) 0 s.ν s.last :=
    Profile.Good.aux (s.last_short h)
  have g := pre.concat pos (row_good r pos h p hp)
  rw [Nat.zero_add,Nat.zero_add] at g
  exact g.at_point y le

end Cut
end CutOverlaps.History.Macro
