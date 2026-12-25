import CutOverlaps.RotationTransport
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Measurability of the rotation test on finite prefixes. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Mirror
open Windows Book Orbit Transport
open ProbabilityTheory
open scoped ProbabilityTheory
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {M : Set (Turn K)} {m h : ℕ} {B η : ℝ} {θ : Space K} {U : Turn K}
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

def ratio (s : A → RatioMark K) (m : ℕ) (x : Path A) := (multiply s m x).ratio
def spun (s : A → RatioMark K) (m : ℕ) (θ : Space K) (x : Path A) := angle s m x θ
omit [Nonempty A] in
theorem ratio_meas (s : A → RatioMark K) (m : ℕ) : Measurable (ratio s m) := by
  apply Cells.Known.measurable (P:=words A m)
  intro x y hy
  rw [ratio,ratio,multiply_depends _ _ (show block 0 m y = block 0 m x from hy)]

omit [Nonempty A] in
theorem spun_meas (s : A → RatioMark K) (m : ℕ) (θ : Space K) : Measurable (spun s m θ) := by
  intro D _
  apply Angles.cells_measurable (words A m)
  intro x hx y hy
  rw [mem_preimage,spun,angle,multiply_depends _ _ (show block 0 m y = block 0 m x from hy)]
  exact hx

omit [Nonempty A] in
theorem bad_meas (s : A → RatioMark K) (m h : ℕ) (U : Turn K) (θ : Space K) :
    MeasurableSet {w : Path A × Path A | ¬ matching s m h U θ w.1 w.2} :=
  ((measurableSet_eq_fun ((ratio_meas s m).comp measurable_fst)
    ((ratio_meas s m).comp measurable_snd)).inter (measurableSet_le
      (((spun_meas s m θ).comp measurable_fst).dist ((spun_meas s m (U θ)).comp measurable_snd))
      measurable_const)).compl


end Mirror
end CutOverlaps.Dictionary.MetricCode
end
