import CutOverlaps.PairResidualEntropy
import CutOverlaps.PairMetricOriginal

/-! Reduction to arbitrarily long good lengths. This form allows
an auxiliary block size followed by lengths divisible by that size.
Only finite partitions of original word laws enter the hypothesis. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

variable {V : Plane K}

def cheap (s : A → RatioMark K) (c : A → Space K) (p : Process A) (V : Plane K) :=
  ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, residual s c p V n ≤ ε * n

theorem cheap_iff (hp : p.Positive) (v : invariant s V) :
    cheap s c p V ↔
      rateOf (induced s c V) p ≤ dim r (normalized norm V) p * Natural.chi p s := by
  have lim := residual_limit r norm p hp v
  constructor
  · intro h
    by_contra! gap
    obtain ⟨ε,pos,lt⟩ := exists_between (sub_pos.mpr gap)
    obtain ⟨m,high⟩ := eventually_atTop.mp (lim.eventually_const_lt lt)
    obtain ⟨n,big,small⟩ := h ε pos (m+1)
    have pn : 0 < (n:ℝ) := by exact_mod_cast (Nat.succ_pos m).trans_le big
    exact (high n (Nat.le_of_succ_le big)).not_ge ((div_le_iff₀ pn).mpr small)
  intro le ε pos m
  have h := lim.eventually_lt_const ((sub_nonpos.mpr le).trans_lt pos)
  obtain ⟨n,⟨small,big⟩,high⟩ := ((h.and (eventually_ge_atTop m)).and (eventually_gt_atTop 0)).exists
  exact ⟨n,big,(div_le_iff₀ (Nat.cast_pos.mpr high)).mp small.le⟩

def packetTarget :=
  ∀ V, invariant s V → strictAbove r norm p V → cheap s c p V

theorem packet_iff (hp : p.Positive) :
    minimum r norm p ↔ packetTarget r norm p := by
  rw [criterion r norm p hp]
  exact ⟨fun h V v high => (cheap_iff r norm p hp v).mpr (h V v high),
    fun h V v high => (cheap_iff r norm p hp v).mp (h V v high)⟩

theorem reduction (hp : p.Positive) {b : A → Space K} {B : ℝ}
    (pos : 0 < B) (eq : ∀ i, B • c i = b i) :
    ordinary s b p ↔ packetTarget r norm p := by
  rw [ordinary_iff r norm p pos eq,packet_iff r norm p hp]


end CutOverlaps.Dictionary.MetricCode
