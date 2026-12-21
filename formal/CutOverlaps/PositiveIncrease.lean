import CutOverlaps.MergedEntropy
import CutOverlaps.RecoveredInformation

/-! A fixed block length with a uniform strictly positive
increment of point information, and the resulting positive
asymptotic rate. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Cells Components Observation

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    [CompactSpace X] [BorelSpace X] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    (inj : ∀ i, Function.Injective (f i).map) (p : Process A)

include inj in
theorem uniform_increase (hp : p.Positive) (shrink : Shrinking f) (moves : Avoid.Moving f) :
    ∃ a : ℕ, 0 < a ∧ ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ,
      (s.observed meas).pointInfo p b + c ≤ (s.observed meas).pointInfo p (b+a) := by
  let z := s.point (Classical.arbitrary (Path A))
  obtain ⟨a,pos,δ,live,u,v,separated⟩ := Avoid.separated shrink z moves
  have apart : Disjoint (range (Components.point f a u).map) (range (Components.point f a v).map) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
    have gt := live.trans (separated x y)
    rw [eq,dist_self] at gt
    exact lt_irrefl _ gt
  have ne : u ≠ v := by
    rintro rfl
    exact disjoint_left.mp apart (mem_range_self z) (mem_range_self z)
  obtain ⟨c,positive,lower⟩ := PairReader.uniform_cost p hp ne
  exact ⟨a,pos,c,positive,fun b => (add_le_add le_rfl (lower b)).trans
    (PairReader.increase p s meas inj apart b)⟩

include inj in
theorem lower_from_increase {a : ℕ} {c : ℝ} (pos : 0 < a)
    (increase : ∀ b : ℕ, (s.observed meas).pointInfo p b + c ≤
      (s.observed meas).pointInfo p (b+a)) :
    c/a ≤ (s.observed meas).projection p := by
  have lower (k : ℕ) : k*c ≤ (s.observed meas).pointInfo p (k*a) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact sub_nonneg.mpr ((s.observed meas).alone_le p _)
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,Nat.succ_mul]
      exact (add_le_add ih le_rfl).trans (increase _)
  apply ge_of_tendsto ((s.info_limit meas inj p).comp (progression pos))
  filter_upwards [eventually_gt_atTop 0] with k hk
  change c/a ≤ (s.observed meas).pointInfo p (k*a) / (k*a:ℕ)
  rw [Nat.cast_mul,le_div_iff₀ (by positivity)]
  convert lower k using 1
  field_simp

include inj in
theorem projection_pos (hp : p.Positive) (shrink : Shrinking f) (moves : Avoid.Moving f) :
    0 < (s.observed meas).projection p := by
  obtain ⟨a,pos,c,live,increase⟩ := s.uniform_increase meas inj p hp shrink moves
  exact (div_pos live (Nat.cast_pos.mpr pos)).trans_le
    (s.lower_from_increase meas inj p pos increase)

end CutOverlaps.Phase.Presentation
