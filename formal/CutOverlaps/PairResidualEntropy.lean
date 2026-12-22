import CutOverlaps.PairMetricPrice
import CutOverlaps.CellInfo

/-! The missing entropy can be read directly in the exact quotient
dictionary, conditionally on the natural translation cell. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] (p : Process A)

theorem price_zero {Y X : Cells (Path A)} (h : X.refines Y) :
    entropy p.law univ Y X = 0 := by
  simp only [entropy,score,absorbed h,sub_self,integral_zero]

theorem under_price {X Y Z : Cells (Path A)} (h : (X.pair Y).refines Z) :
    entropy p.law univ Z X ≤ entropy p.law univ Y X := by
  have e := balance p.law univ Z X Y
  rw [price_zero p h,add_zero] at e
  exact (le_add_of_nonneg_right (entropy_nonneg p.law MeasurableSet.univ _ _)).trans_eq e

theorem submodular_entropy {X Y I S : Cells (Path A)}
    (pair : (X.pair Y).refines I) (left : X.refines S) (right : Y.refines S) :
    entropyOf p I + entropyOf p S ≤ entropyOf p X + entropyOf p Y := by
  have low := swap_cost p Y S
  rw [price_zero p right,add_zero] at low
  have bound := (under_price p pair).trans (entropy_mono p.law MeasurableSet.univ Y left)
  have nn := entropy_nonneg p.law MeasurableSet.univ X I
  linarith only [bound,nn,low,swap_cost p X I]

variable [MeasurableSingletonClass A] [Fintype A] [Nonempty A] {V : Plane K}

def residual (s : A → RatioMark K) (c : A → Space K) (p : Process A)
    (V : Plane K) (n : ℕ) :=
  entropy p.law univ (productLabel (induced s c V) n) (Natural.word s (offsets c V) n)

theorem reverse_bill (v : invariant s V) :
    Tendsto (fun n : ℕ =>
      entropy p.law univ (Natural.word s (offsets c V) n) (productLabel (induced s c V) n) / n)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Similarity.negligible (Fintype.card A)) ?_ ?_
  · exact fun _ => div_nonneg (entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)
  intro n
  exact div_le_div_of_nonneg_right
    (((under_price p (observable v n)).trans (conditional_le p _ _)).trans
      (Similarity.price p n)) (Nat.cast_nonneg _)

theorem residual_limit (hp : p.Positive) (v : invariant s V) :
    Tendsto (fun n : ℕ => residual s c p V n / n) atTop
      (𝓝 (rateOf (induced s c V) p - dim r (normalized norm V) p * Natural.chi p s)) := by
  have h := ((rate_limit (induced s c V) p).add (reverse_bill (c := c) p v)).sub
    (Natural.mean_equation hp (dim_spec r (normalized norm V) p).pointwise)
  rw [add_zero] at h
  apply h.congr
  intro n
  dsimp only [Natural.charge,residual]
  rw [←add_div,←sub_div,swap_cost p,add_sub_cancel_left]


end CutOverlaps.Dictionary.MetricCode
