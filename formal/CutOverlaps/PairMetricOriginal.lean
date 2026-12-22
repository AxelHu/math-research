import CutOverlaps.PairMetricCoding
import CutOverlaps.PairMetricMinimum

/-! The ordinary minima and their exact strict-case criterion on
the original coding and the actual algebraic quotient dictionaries.
No normalization, spanning or rotation condition appears in the criterion. -/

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

variable {b : A → Space K} {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i)

def ordinary (s : A → RatioMark K) (b : A → Space K) (p : Process A) :=
  ∀ T, invariant s T → IsLeast (scores s b p T) (projected s b p T)

def strictEndpoint (s : A → RatioMark K) (b : A → Space K) (p : Process A) :=
  ∀ T, invariant s T →
    (∀ W, T < W → invariant s W → projected s b p T <
      (finrank ℝ W : ℝ) - (finrank ℝ T : ℝ) + projected s b p W) →
    rateOf (induced s b T) p ≤ projected s b p T * Natural.chi p s

include pos eq in
theorem scores_eq (T : Plane K) : scores s b p T = scores s c p T := by
  ext y
  constructor
  · rintro ⟨W,le,w,rfl⟩
    exact ⟨W,le,w,by rw [scaled_rate pos eq p w]⟩
  rintro ⟨W,le,w,rfl⟩
  exact ⟨W,le,w,by rw [scaled_rate pos eq p w]⟩

include pos eq in
theorem ordinary_iff : ordinary s b p ↔ minimum r norm p := by
  apply forall_congr'
  intro T
  apply forall_congr'
  intro t
  rw [scores_eq p pos eq,projected_eq r norm pos eq p t]

include pos eq in
theorem endpoint_iff : strictEndpoint s b p ↔ strictCase r norm p := by
  apply forall_congr'
  intro T
  apply forall_congr'
  intro t
  rw [scaled_rate pos eq p t,projected_eq r norm pos eq p t]
  apply imp_congr_left
  apply forall_congr'
  intro W
  apply forall_congr'
  intro _
  apply forall_congr'
  intro w
  rw [projected_eq r norm pos eq p w]

theorem ordinary_criterion (hp : p.Positive) (contract : ∀ i, (s i).ratio < 1) :
    ordinary s b p ↔ strictEndpoint s b p := by
  obtain ⟨B,c,pos,norm,eq⟩ := rescale b contract
  let r := ClockRange.make s contract
  rw [ordinary_iff r norm p pos eq,endpoint_iff r norm p pos eq,criterion r norm p hp]


end CutOverlaps.Dictionary.MetricCode
