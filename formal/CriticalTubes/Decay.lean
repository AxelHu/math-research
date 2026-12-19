import CriticalTubes.Integrated
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.MeanInequalities

noncomputable section

open MeasureTheory Real Filter Topology

namespace CriticalTubes

variable {ι Ω : Type*}

variable {s : Finset ℕ} {r D : ℝ}

/-- Sum by distance on one side, without counting a missing scale. -/
theorem sum_by_distance (f : ℕ → ℕ) (h : Set.InjOn f (↑s))
    (hp : ∀ i ∈ s, 0 < f i) (hr : 0 ≤ r) (hr' : r < 1) :
    (∑ i ∈ s, r ^ f i) ≤ r / (1 - r) := by
  let g := fun i => f i - 1
  have hg : Set.InjOn g (↑s) := by
    intro i hi j hj he
    apply h hi hj
    have hi' := hp i hi
    have hj' := hp j hj
    unfold g at he
    omega
  calc
    _ = r * ∑ n ∈ s.image g, r ^ n := by
      rw [Finset.sum_image hg, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (hp i hi)]
    _ ≤ r * ∑' n : ℕ, r ^ n :=
      mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr hr').sum_le_tsum _
        (fun i _ => pow_nonneg hr i)) hr
    _ = _ := by rw [tsum_geometric_of_lt_one hr hr', div_eq_mul_inv]

def forward (D r : ℝ) (i j : ℕ) : ℝ := if i < j then D * r ^ (j - i) else 0

theorem forward.row (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1) (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s, forward D r i j ≤ D * (r / (1 - r)) := by
  unfold forward
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hD
  refine sum_by_distance (fun j => j - i) ?_ ?_ hr hr'
  · intro j hj k hk h
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' := (Finset.mem_filter.mp hk).2
    dsimp at h
    omega
  · exact fun j hj => Nat.sub_pos_of_lt (Finset.mem_filter.mp hj).2

theorem forward.column (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1) (s : Finset ℕ) (j : ℕ) :
    ∑ i ∈ s, forward D r i j ≤ D * (r / (1 - r)) := by
  unfold forward
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hD
  refine sum_by_distance (fun i => j - i) ?_ ?_ hr hr'
  · intro i hi k hk h
    have hi' := (Finset.mem_filter.mp hi).2
    have hk' := (Finset.mem_filter.mp hk).2
    dsimp at h
    omega
  · exact fun i hi => Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2

/-- A single one-sided geometric overlap estimate controls the entire
off-diagonal part. The orientation in the arithmetic mean is retained. -/
theorem forward_bound {O : ℕ → ℕ → ℝ} {γ : ℕ → ℝ} {u v : ℝ}
    (hg : ∀ i ∈ s, 0 ≤ γ i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v = 1)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i < j →
      O i j ≤ D * r ^ (j - i) * (γ i ^ u * γ j ^ v)) :
    (∑ i ∈ s, ∑ j ∈ s, if i < j then O i j else 0) ≤
      D * (r / (1 - r)) * ∑ i ∈ s, γ i := by
  apply kernel_bound (K := forward D r) hg hu hv h
    (fun i _ => forward.row hD hr hr' s i) (fun j _ => forward.column hD hr hr' s j)
  intro i hi j hj
  unfold forward
  split_ifs with he
  · exact (ho i hi j hj he).trans (mul_le_mul_of_nonneg_left
      (Real.geom_mean_le_arith_mean2_weighted hu hv (hg i hi) (hg j hj) h)
      (mul_nonneg hD (pow_nonneg hr _)))
  · simp

end CriticalTubes
