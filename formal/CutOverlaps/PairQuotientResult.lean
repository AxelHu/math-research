import CutOverlaps.PairQuotientCoding
import CutOverlaps.PairQuotientBound
import CutOverlaps.HistorySimDichotomy

/-! The homothetic minimum over real subspaces. If none of the
costs equals D, then both endpoints and every one-dimensional
quotient are strict. The strict case forces equality at the zero
kernel. No selection of a limiting sequence of directions is needed. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.History.Sim.Frame
open Components Dictionary Dictionary.Transfer Dictionary.Past
open Dictionary.Past.Quotient Dictionary.Past.Dynamic Dictionary.Packet Module

variable {A : Type*} (q : Frame A) (real : q.real) {V : Plane (Fin 2)}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

include real

theorem below_cost (hp : p.Positive) {D : ℝ} (dim : Ball.Exact (q.image p) D)
    (cap : D ≤ 2) (le : D * Natural.chi p q.marker ≤ rateOf q.letter p)
    (V : Plane (Fin 2)) : D ≤ q.cost p V := by
  by_cases lo : V = ⊥
  · rw [lo,q.bot_cost real]
    exact (le_div_iff₀ (q.chi_pos p)).mpr le
  by_cases hi : V = ⊤
  · rw [hi,q.top_cost]
    exact cap
  have rank := proper_rank lo hi
  rw [cost,rank,Nat.cast_one]
  exact (q.projected_bound p rank dim (q.projected_exact real p rank hp)).trans
    (add_le_add_right (min_le_right _ _) _)

theorem strict_gap (hp : p.Positive) {D : ℝ} (cap : D < 2)
    (strict : ∀ V, D < q.cost p V) : properGap (q.image p) q.marker D := by
  intro V lo hi _
  have rank := proper_rank lo hi
  refine ⟨_,?_,q.projected_exact real p rank hp⟩
  rw [add_min]
  refine lt_min ?_ (strict V)
  rw [rank,Nat.cast_one]
  linarith only [cap]

theorem real_dimension (hp : p.Positive) :
    ∃ D, Ball.Exact (q.image p) D ∧ 0 ≤ D ∧
      D * Natural.chi p q.marker ≤ rateOf q.letter p ∧
      (∀ V, D ≤ q.cost p V) ∧ ∃ V, D = q.cost p V := by
  obtain ⟨D,dim,nn,cap,le,eq⟩ := q.dichotomy p hp
  have lower := q.below_cost real p hp dim cap le
  refine ⟨D,dim,nn,le,lower,?_⟩
  by_contra! ne
  have strict := fun V => lt_of_le_of_ne (lower V) (ne V)
  have lt : D < 2 := (strict ⊤).trans_eq (q.top_cost p)
  have equality := eq lt (fun _ => q.strict_gap real p hp lt strict)
  apply ne ⊥
  rw [q.bot_cost real,eq_div_iff (q.chi_pos p).ne']
  exact equality.symm

end CutOverlaps.History.Sim.Frame