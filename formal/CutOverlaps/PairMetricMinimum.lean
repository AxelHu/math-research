import CutOverlaps.PairMetricPrice
import CutOverlaps.PairMetricSaturation

/-! An exact reduction of all the stationary projection formulae to
the invariant quotients with strict loss towards every larger quotient.
Neither direction uses a rotation-entropy hypothesis. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {T W : Plane K}

def scores (s : A → RatioMark K) (c : A → Space K) (p : Process A) (T : Plane K) : Set ℝ :=
  {y | ∃ W, T ≤ W ∧ invariant s W ∧
    (finrank ℝ W : ℝ) - (finrank ℝ T : ℝ) + rateOf (induced s c W) p / Natural.chi p s = y}

def minimum :=
  ∀ T, invariant s T → IsLeast (scores s c p T) (dim r (normalized norm T) p)

def strictCase :=
  ∀ W, invariant s W → strictAbove r norm p W →
    rateOf (induced s c W) p ≤ dim r (normalized norm W) p * Natural.chi p s

theorem score_bound (hp : p.Positive) (t : invariant s T) :
    dim r (normalized norm T) p ∈ lowerBounds (scores s c p T) := by
  rintro _ ⟨W,le,w,rfl⟩
  exact (loss_relative r norm p le t w).trans (add_le_add le_rfl
    ((le_div_iff₀ (positive_clock p r)).mpr (quotient_lower r norm p hp w)))

theorem minimum_of_strict (hp : p.Positive) (h : strictCase r norm p) :
    minimum r norm p := by
  intro T t
  obtain ⟨W,sat,high⟩ := maximal r norm p t
  have e := le_antisymm (h W sat.2.1 high) (quotient_lower r norm p hp sat.2.1)
  exact ⟨⟨W,sat.1,sat.2.1,by rw [e,mul_div_cancel_right₀ _ (positive_clock p r).ne',
    ←sat.2.2]⟩,score_bound r norm p hp t⟩

theorem strict_of_minimum (hp : p.Positive) (h : minimum r norm p) :
    strictCase r norm p := by
  intro T t high
  obtain ⟨W,le,w,e⟩ := (h T t).1
  rcases le.eq_or_lt with rfl|lt
  · rw [sub_self,zero_add] at e
    exact (div_le_iff₀ (positive_clock p r)).mp e.le
  have gap := high _ lt w
  have bound := (le_div_iff₀ (positive_clock p r)).mpr (quotient_lower r norm p hp w)
  exact False.elim ((gap.trans_le (add_le_add le_rfl bound)).ne e.symm)

theorem criterion (hp : p.Positive) :
    minimum r norm p ↔ strictCase r norm p :=
  ⟨strict_of_minimum r norm p hp,minimum_of_strict r norm p hp⟩

theorem origin (h : minimum r norm p) :
    IsLeast {y | ∃ W, invariant s W ∧
      (finrank ℝ W : ℝ) + rateOf (induced s c W) p / Natural.chi p s = y} (dim r norm p) := by
  have e := h ⊥ inv_bot
  rw [dim_bot r norm p] at e
  simpa only [scores,bot_le,true_and,finrank_bot,Nat.cast_zero,sub_zero] using e


end CutOverlaps.Dictionary.MetricCode
