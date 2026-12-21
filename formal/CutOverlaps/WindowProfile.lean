import CutOverlaps.GridPoint
import CutOverlaps.SpatialCells

/-! The starting grid may have arbitrarily high precision.
Conditioning on the input grid at the same level pays its
entire entropy by stationarity. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Cells Components Observation Angles

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype K] [MeasurableSingletonClass A] [Fintype A]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    (p : Process A)

def rows (n u : ℕ) := (words A n).pair (Grid.moved (s.coding.cell 0 u) n)

theorem window (n u L : ℕ) :
    entropyOf p (s.coding.cell 0 (u+L)) - entropyOf p (s.coding.cell 0 u) ≤
      (s.observed meas).pointInfo p n +
        entropy p.law univ (s.coding.cell 0 (u+L)) (s.rows n u) := by
  let X := s.coding.cell 0 (u+L)
  let Y := Grid.moved (s.coding.cell 0 u) n
  let W := words A n
  let Z := s.observed meas
  obtain ⟨R,read⟩ := s.grid_reading meas 0 (u+L)
  have le : Z.alone p W ≤ entropy p.law univ W X := by
    rw [show X = Z.read R from read.symm]
    exact Z.alone_read p W R
  have st : entropyOf p Y = entropyOf p (s.coding.cell 0 u) :=
    entropy_shift p (s.coding.cell 0 u) n
  change entropyOf p X - entropyOf p (s.coding.cell 0 u) ≤
    entropyOf p W - Z.alone p W + entropy p.law univ X (W.pair Y)
  linarith only [st,le,swap_cost p X W,balance p.law univ X W Y,
    conditional_le p Y W,entropy_nonneg p.law MeasurableSet.univ Y (W.pair X)]

theorem full_price (K : Type*) [Fintype K] (L : ℕ) :
    bits (1/(boxes K (2*2^L):ℝ)) ≤ Fintype.card K*((L:ℝ)+3) := by
  have base : (2:ℝ)*(2*2^L)+1 ≤ 2^(L+3) := by
    rw [pow_add]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)]
  have pos : 0 < (2:ℝ)*(2*2^L)+1 := by positivity
  unfold bits boxes
  push_cast
  rw [one_div,Real.log_inv,neg_neg,Real.log_pow]
  apply (div_le_iff₀ log_two_pos).mpr
  have q := Real.log_le_log pos base
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at q
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left q (Nat.cast_nonneg _)

end CutOverlaps.Phase.Presentation
