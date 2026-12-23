import CutOverlaps.HistoryScanLists

/-! Reading a point, or a shifted point, to a prescribed number
of dyadic digits with a uniform loss. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

theorem read_moved {v j k : ℕ} {P : Cells (Path q.R)}
    (close : ∀ x y, y ∈ P.atPoint x →
      dist (q.point φ (shift j x)) (q.point φ (shift j y)) ≤ 2^k*period v) :
    entropy q.paths univ (Grid.moved (q.location p v) j) P ≤ ((k:ℝ)+2)*2 := by
  have h := (lists _ (q.offset p) (q.precision p close)).price q.paths
    (by positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul,Clock.binary_price,Fintype.card_bool] at h
  push_cast at h
  exact h

theorem read {v k : ℕ} {P : Cells (Path q.R)}
    (close : ∀ x y, y ∈ P.atPoint x →
      dist (q.point φ x) (q.point φ y) ≤ 2^k*period v) :
    entropy q.paths univ (q.location p v) P ≤ ((k:ℝ)+2)*2 := by
  rw [← Coding.moved_zero (q.location p v)]
  exact read_moved q p (by simpa [shift] using close)

theorem predict (j v : ℕ) :
    entropy q.paths univ (q.location p v)
      ((CutOverlaps.words q.R j).pair (Grid.moved (q.location p v) j)) ≤ 6 := by
  refine (read q p (k := 1) ?_).trans (by norm_num)
  intro x y h
  rw [pow_one]
  exact (q.forward_prefix p h.1).trans (q.size p h.2)

theorem point_nonneg (v : ℕ) : 0 ≤ pointPrice q p v :=
  entropy_nonneg q.paths MeasurableSet.univ _ _

theorem point_mono : Monotone (pointPrice q p) :=
  fun _ _ h => Shared.monotone q.paths (q.nested p h) (blank _)

theorem upper (B : ℕ) (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^B)
    (v : ℕ) : pointPrice q p v ≤ ((B:ℝ)+v+2)*2 := by
  rw [←Nat.cast_add]
  refine read q p ?_
  intro x y _
  have d := cap _ _ (q.point_mem p x) (q.point_mem p y)
  rw [pow_add,mul_assoc,Clock.shift_period le_rfl,Nat.sub_self]
  simpa only [period,tolerance_nat,pow_zero,mul_one] using d


end CutOverlaps.History.Sets.Scan
