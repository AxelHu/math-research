import CutOverlaps.HistoryTailUniform

/-! Finite packet components with their true distribution and pointwise
costs. The constructors permit arbitrary independent outside records,
including zero-probability records and repetitions of the same map. -/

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

structure Batch (D : Distortion.Data G.map Line.segment) (n k : ℕ) (a c : ℝ)
    {A : Type} [Fintype A] [MeasurableSpace A] (ν : Measure A) (U : A → Piece G) : Prop where
  tape : Tape D n (a*n) k c (expect ν U)
  low : ∀ i, k*(n:ℝ) ≤ (U i).cost
  high : ∀ i, charge D (U i) ≤ k*n+c

omit [Fintype A] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem prod_weight (i : A) (j : B) : (ν.prod μ).real {(i,j)} = ν.real {i}*μ.real {j} := by
  rw [←singleton_prod_singleton,measureReal_prod_prod]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem sum_prod (W : A × B → Piece G) (f : Piece G → ℝ) :
    expect (ν.prod μ) W f = ∑ i, ν.real {i} * expect μ (fun j => W (i,j)) f := by
  rw [expect,Fintype.sum_prod_type]
  simp only [prod_weight,expect,Finset.mul_sum,mul_assoc]

omit [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem expect_join : expect (ν.prod μ) (fun z => (U z.1).join (V z.2)) =
    join (expect ν U) (expect μ V) := by
  funext g
  rw [sum_prod]
  rfl

theorem Sep.batch (p : Sep D a) (pos : 0 ≤ a) (n k : ℕ) :
    Batch D n k a (k*(p.extra+toll D)+toll D)
      (p.restart n k).ν (p.restart n k).piece where
  tape := by
    have eq : expect (p.restart n k).ν (p.restart n k).piece = (p.restart n k).avg := by
      funext g
      simp only [expect,Draw.avg,Draw.weight]
    rw [eq]
    exact (p.tape pos n k).weaken (le_add_of_nonneg_right (toll_nn D))
  low i := (p.restart_cost n k i).1
  high i := by
    rw [charge,←add_assoc]
    exact add_le_add_left (p.restart_cost n k i).2 _

namespace Batch

omit [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem concat (h : Batch D n k a c ν U) (g : Batch D n l a e μ V) :
    Batch D n (k+l) a (c+e) (ν.prod μ) (fun z => (U z.1).join (V z.2)) where
  tape := by
    rw [expect_join]
    exact h.tape.concat g.tape
  low z := by
    rw [Nat.cast_add]
    linarith only [h.low z.1,g.low z.2,Piece.cost_lower (U z.1) (V z.2)]
  high z := by
    rw [Nat.cast_add]
    linarith only [h.high z.1,g.high z.2,charge_join D (U z.1) (V z.2)]

omit [MeasurableSingletonClass B] [IsProbabilityMeasure μ] in
theorem mix [Nonempty A] {W : A × B → Piece G}
    (h : ∀ i, Batch D n k a c μ (fun j => W (i,j))) :
    Batch D n k a (toll D+c) (ν.prod μ) W where
  tape := by
    rw [show expect (ν.prod μ) W = _ from funext (sum_prod W (ν := ν) (μ := μ))]
    exact Tape.mix ν (Q := fun i => expect μ (fun j => W (i,j))) (fun i => (h i).tape)
  low z := (h z.1).low z.2
  high z := ((h z.1).high z.2).trans
    (add_le_add le_rfl (le_add_of_nonneg_left (toll_nn D)))

end Batch
end CutOverlaps.History.Tail
