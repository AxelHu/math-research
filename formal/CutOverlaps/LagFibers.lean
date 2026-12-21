import CutOverlaps.LagProfile

/-! Summation over clock fibers. For each fixed earlier
level, the aligned later rows have total cost at most K n.
Summing the earlier weights then gives K n squared. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Lags.Profile

variable {A : Type*} {n K : ℕ} (b : Profile A n) {J : Finset ℕ}

theorem fibers (v : Word A n) (f : ℕ → ℤ)
    (few : ∀ t, (J.filter (fun j => f j = t)).card ≤ K) :
    ∑ j ∈ J, b.weight v (f j) ≤ (K:ℝ)*n := by
  have maps (j) (hj : j ∈ J) : f j ∈ J.image f := mem_image_of_mem _ hj
  rw [←sum_fiberwise_of_maps_to maps]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.total v (J.image f)) (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro t _
  calc
    _ = ∑ _ ∈ J.filter (fun j => f j = t), b.weight v t := by
      exact sum_congr rfl fun j hj => congrArg (b.weight v) (mem_filter.mp hj).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (few t)) (b.nn _ _)

theorem packed (u v : Word A n) (a : ℤ) (c : ℕ → ℤ)
    (few : ∀ t, (J.filter (fun j => c j = t)).card ≤ K) :
    ∑ j ∈ J, b.cost u v a (c j) ≤ (K:ℝ)*n*n := by
  have full (h : ℤ) : ∑ j ∈ J, b.weight v (h+a-c j) ≤ (K:ℝ)*n := by
    apply b.fibers
    intro t
    refine (card_le_card ?_).trans (few (h+a-t))
    intro j hj
    obtain ⟨inJ,eq⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨inJ,by omega⟩
  unfold cost
  rw [←Summable.tsum_finsetSum (fun j _ => b.summable u v a (c j))]
  refine Real.tsum_le_of_sum_le (fun _ => sum_nonneg
    (fun _ _ => mul_nonneg (b.nn _ _) (b.nn _ _))) ?_
  intro T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.total u T)
    (show 0 ≤ (K:ℝ)*n by positivity))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro h _
  rw [←mul_sum,mul_comm ((K:ℝ)*n)]
  exact mul_le_mul_of_nonneg_left (full h) (b.nn _ _)

end CutOverlaps.Lags.Profile
