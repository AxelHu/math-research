import CutOverlaps.HistoryTailBatch

/-! Realizing a batch within fixed exterior factors and rewriting its
alphabet by a weight-preserving equivalence. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {C L N : ℕ} {θ β : ℝ} {q : Source K}

variable {A B X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure B} [IsProbabilityMeasure μ]
    {U : A → Piece G} {V : B → Piece G}

namespace Batch

omit [MeasurableSingletonClass A] [IsProbabilityMeasure ν] in
theorem surround (h : Batch D n k a c ν U) (P Q : Piece G)
    (left : charge D P ≤ b) (right : charge D Q ≤ d) :
    Batch D n k a (b+c+d) ν (fun i => P.join ((U i).join Q)) where
  tape := by
    have eq : expect ν (fun i => P.join ((U i).join Q)) =
        join (join (pure P) (expect ν U)) (pure Q) := by
      funext g
      simp only [join,pure,expect,Piece.join_assoc]
    rw [eq]
    have ok := ((Tape.fixed P left).concat h.tape).concat (Tape.fixed Q right)
    rwa [Nat.zero_add,Nat.add_zero] at ok
  low i := by
    have p := cost_nn P
    have q := cost_nn Q
    linarith only [p,q,h.low i,Piece.cost_lower (U i) Q,Piece.cost_lower P ((U i).join Q)]
  high i := by
    linarith only [left,right,h.high i,charge_join D (U i) Q,
      charge_join D P ((U i).join Q)]

omit [MeasurableSingletonClass A] [IsProbabilityMeasure ν]
  [MeasurableSingletonClass B] [IsProbabilityMeasure μ] in
theorem reindex (h : Batch D n k a c ν U) (f : B ≃ A)
    (weight : ∀ i, μ.real {i} = ν.real {f i}) (map : ∀ i, V i = U (f i)) :
    Batch D n k a c μ V where
  tape := by
    have eq : expect μ V = expect ν U := by
      funext g
      exact Fintype.sum_equiv f _ _ fun i => by rw [weight,map]
    rw [eq]
    exact h.tape
  low i := by rw [map]; exact h.low _
  high i := by rw [map]; exact h.high _

omit [MeasurableSingletonClass A] [IsProbabilityMeasure ν] in
theorem weaken (h : Batch D n k a c ν U) (le : c ≤ b) : Batch D n k a b ν U :=
  ⟨h.tape.weaken le,h.low,fun i => (h.high i).trans (add_le_add le_rfl le)⟩

theorem realize {r : Original G q} (h : Batch D n k a c q.ν r.piece)
    (budget : c ≤ C*n) : Realization D r n k C a where
  tape := h.tape.weaken budget
  low := h.low
  high i := (cost_le_charge D _).trans
    ((h.high i).trans (add_le_add le_rfl budget))

end Batch

end CutOverlaps.History.Tail
