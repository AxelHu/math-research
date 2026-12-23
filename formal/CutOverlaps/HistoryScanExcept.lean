import CutOverlaps.HistoryScanTypical

/-! Separate the error on the good event from the worst possible
loss on its complement. Both are measured on the translated grid. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

theorem except_moved {v j k L : ℕ} {T : Set (Path q.R)}
    (mT : MeasurableSet T) (pk : 0 < k) (P : Cells (Path q.R))
    (all : ∀ x y, y ∈ P.atPoint x →
      dist (q.point φ (shift j x)) (q.point φ (shift j y)) ≤ 2^L*period v)
    (good : ∀ x ∈ T, ∀ y ∈ T, y ∈ P.atPoint x →
      dist (q.point φ (shift j x)) (q.point φ (shift j y)) ≤ 2^k*period v) :
    entropy q.paths univ (Grid.moved (q.location p v) j) P ≤
      ((k:ℝ)+2)*2 + (1+q.paths.real Tᶜ*((L:ℝ)+2)*2) := by
  have cover := lists _ (q.offset p) (q.precision p all)
  let Y := Grid.moved (q.location p v) j
  have e := Clock.except_relative q.paths mT Y P (by positivity) cover (((k:ℝ)+2)*2)
  rw [Clock.binary_price,Fintype.card_bool] at e
  push_cast at e
  rw [mul_assoc (q.paths.real Tᶜ)]
  apply e
  refine read_moved q p ?_
  intro x y h
  by_cases hx : x ∈ T
  · exact good x hx y ((Clock.backup_good mT Y hx).mp h.2) h.1
  have hit := Clock.backup_bad mT Y hx h.2
  have step : (2:ℝ) ≤ 2^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k from pk)
  exact (q.size p (w := shift j x) (u := shift j y) hit).trans
    (mul_le_mul_of_nonneg_right step (period_pos _).le)

theorem except {v k L : ℕ} {T : Set (Path q.R)}
    (mT : MeasurableSet T) (pk : 0 < k) (P : Cells (Path q.R))
    (all : ∀ x y, y ∈ P.atPoint x → dist (q.point φ x) (q.point φ y) ≤ 2^L*period v)
    (good : ∀ x ∈ T, ∀ y ∈ T, y ∈ P.atPoint x →
      dist (q.point φ x) (q.point φ y) ≤ 2^k*period v) :
    entropy q.paths univ (q.location p v) P ≤
      ((k:ℝ)+2)*2 + (1+q.paths.real Tᶜ*((L:ℝ)+2)*2) := by
  rw [←Coding.moved_zero (q.location p v)]
  exact except_moved q p mT pk P (by simpa [shift] using all) (by simpa [shift] using good)

end CutOverlaps.History.Sets.Scan
