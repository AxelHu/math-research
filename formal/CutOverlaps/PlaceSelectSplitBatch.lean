import CutOverlaps.PlaceSelectSplitSlot

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

variable {Y B X : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {ν : Measure Y} [IsProbabilityMeasure ν] {μ : Measure B} [IsProbabilityMeasure μ]
    {U : Y → List A} {W : B → List A}

structure Batch (d : Disks.Ground F K D I V i r) (n k : ℕ) (a c : ℝ)
    {Y : Type} [Fintype Y] [MeasurableSpace Y] (ν : Measure Y) (U : Y → List A) : Prop where
  tape : Tape d n (a*n) k c (expect ν U)
  low : ∀ i, k*(n:ℝ) ≤ loss φ I (U i)
  high : ∀ i, fee d (U i) ≤ k*n+c

omit [Fintype A] [Fintype Y] [MeasurableSingletonClass Y] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem prod_weight (i : Y) (j : B) : (ν.prod μ).real {(i,j)} = ν.real {i}*μ.real {j} := by
  rw [←singleton_prod_singleton,measureReal_prod_prod]

omit [Fintype A] [MeasurableSingletonClass Y] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem sum_prod (W : Y × B → List A) (f : List A → ℝ) :
    expect (ν.prod μ) W f = ∑ i, ν.real {i} * expect μ (fun j => W (i,j)) f := by
  rw [expect,Fintype.sum_prod_type]
  simp only [prod_weight,expect,Finset.mul_sum,mul_assoc]

omit [Fintype A] [MeasurableSingletonClass Y] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem expect_join : expect (ν.prod μ) (fun z => (U z.1) ++ (W z.2)) =
    join (expect ν U) (expect μ W) := by
  funext g
  rw [sum_prod]
  rfl

theorem Sep.batch (p : Sep d a) (pos : 0 ≤ a) (n k : ℕ) :
    Batch d n k a (k*(p.extra+tax d)+tax d)
      (p.restart n k).ν (p.restart n k).word where
  tape := by
    have eq : expect (p.restart n k).ν (p.restart n k).word = (p.restart n k).avg := by
      funext g
      simp only [expect,Draw.avg,Draw.weight]
    rw [eq]
    exact (p.tape pos n k).weaken (le_add_of_nonneg_right (tax_nn d))
  low i := (p.restart_cost n k i).1
  high i := by
    rw [fee,←add_assoc]
    exact add_le_add (le_trans (p.restart_cost n k i).2 (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (show toll d ≤ tax d by
        unfold tax
        linarith only [toll_nn d])) (Nat.cast_nonneg _)))) le_rfl

namespace Batch

omit [MeasurableSingletonClass Y] [MeasurableSingletonClass B]
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem concat (h : Batch d n k a c ν U) (g : Batch d n l a e μ W) :
    Batch d n (k+l) a (c+e) (ν.prod μ) (fun z => (U z.1) ++ (W z.2)) where
  tape := by
    rw [expect_join]
    exact h.tape.concat g.tape
  low z := by
    rw [Nat.cast_add]
    linarith only [h.low z.1,g.low z.2,cost_lower d (U z.1) (W z.2)]
  high z := by
    rw [Nat.cast_add]
    linarith only [h.high z.1,g.high z.2,fee_join d (U z.1) (W z.2)]

omit [MeasurableSingletonClass B] [IsProbabilityMeasure μ] in
theorem mix [Nonempty Y] {W : Y × B → List A}
    (h : ∀ i, Batch d n k a c μ (fun j => W (i,j))) :
    Batch d n k a (tax d+c) (ν.prod μ) W where
  tape := by
    rw [show expect (ν.prod μ) W = _ from funext (sum_prod W (ν := ν) (μ := μ))]
    exact Tape.mix ν (Q := fun i => expect μ (fun j => W (i,j))) (fun i => (h i).tape)
  low z := (h z.1).low z.2
  high z := ((h z.1).high z.2).trans
    (add_le_add le_rfl (le_add_of_nonneg_left (tax_nn d)))

omit [MeasurableSingletonClass Y] [IsProbabilityMeasure ν] in
theorem surround (h : Batch d n k a c ν U) (P Q : List A)
    (left : fee d P ≤ b) (right : fee d Q ≤ δ) :
    Batch d n k a (b+c+δ) ν (fun i => P ++ ((U i) ++ Q)) where
  tape := by
    have eq : expect ν (fun i => P ++ ((U i) ++ Q)) =
        join (join (pure P) (expect ν U)) (pure Q) := by
      funext g
      simp only [join,pure,expect,List.append_assoc]
    rw [eq]
    have ok := ((Tape.fixed P left).concat h.tape).concat (Tape.fixed Q right)
    rwa [Nat.zero_add,Nat.add_zero] at ok
  low i := by
    have p := loss_nn d P
    have q := loss_nn d Q
    linarith only [p,q,h.low i,cost_lower d (U i) Q,cost_lower d P ((U i) ++ Q)]
  high i := by
    linarith only [left,right,h.high i,fee_join d (U i) Q,
      fee_join d P ((U i) ++ Q)]

omit [MeasurableSingletonClass Y] [IsProbabilityMeasure ν]
  [MeasurableSingletonClass B] [IsProbabilityMeasure μ] in
theorem reindex (h : Batch d n k a c ν U) (f : B ≃ Y)
    (weight : ∀ i, μ.real {i} = ν.real {f i}) (map : ∀ i, W i = U (f i)) :
    Batch d n k a c μ W where
  tape := by
    have eq : expect μ W = expect ν U := by
      funext g
      exact Fintype.sum_equiv f _ _ fun i => by rw [weight,map]
    rw [eq]
    exact h.tape
  low i := by rw [map]; exact h.low _
  high i := by rw [map]; exact h.high _

omit [MeasurableSingletonClass Y] [IsProbabilityMeasure ν] in
theorem weaken (h : Batch d n k a c ν U) (le : c ≤ b) : Batch d n k a b ν U :=
  ⟨h.tape.weaken le,h.low,fun i => (h.high i).trans (add_le_add le_rfl le)⟩

end Batch
end Split

end CutOverlaps.History.Sets
