import CutOverlaps.LagOff

/-! Nearby words cost at most n each. All more distant
words together are controlled by alignment at the cut. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags.Profile

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [Fintype Ω] {n N K m : ℕ} (p : Process A) (b : Profile A n) {τ : A → ℝ}

theorem costs (scale : Pace τ K) (N i : ℕ) :
    ∑ j ∈ later (range N) i, b.cost_mean p τ i j ≤ ((K:ℝ)+1)*((n:ℝ)*n) := by
  let S := later (range N) i
  let early (j) := j < i+n
  have sub : S.filter early ⊆ Ico i (i+n) := by
    intro j hj
    obtain ⟨hit,lo⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨(mem_filter.mp hit).2.le,lo⟩
  have first : ∑ j ∈ S.filter early, b.cost_mean p τ i j ≤ (n:ℝ)*n := by
    refine (sum_le_sum (fun j _ => (b.cost_mean_bounds p τ i j).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (by simpa using card_le_card sub)) (Nat.cast_nonneg _)
  have last := b.remote p scale (i := i) (J := S.filter (fun j => ¬ early j))
    (fun _ hj => le_of_not_gt (mem_filter.mp hj).2)
  rw [←sum_filter_add_sum_filter_not S early]
  exact (add_le_add first last).trans_eq (by ring)

theorem mean (q : Schedule Ω N n m) (pos : 0 < n) (scale : Pace τ K) :
    (∑ u, q.prob u * crowd (q.starts u) (b.cost_mean p τ)) ≤
      (m:ℝ)*n + N*((K:ℝ)+1) :=
  q.mean (fun i j => (b.cost_mean_bounds p τ i j).1)
    (fun i => (b.cost_mean_bounds p τ i i).2) (b.costs p scale N) pos

end CutOverlaps.Lags.Profile
