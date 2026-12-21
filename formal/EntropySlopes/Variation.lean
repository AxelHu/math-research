import EntropySlopes.Deterministic

/-!
# Total rounding error and variation on an eighth-bit mesh

All inequalities are simultaneous over the entire mesh. The bounds
charge only the total increase of the deficit, not one constant per bit.
-/

open Finset

noncomputable section

namespace EntropySlopes
namespace NoiseCurve

variable {d : ℕ} (A : NoiseCurve d) {r : ℝ}

/-- The deterministic integer chosen by the local mean-value estimate. -/
def step (i : ℕ) : ℤ := Classical.choose (A.round_mean i).2

def error (i : ℕ) := |A.mean (i+2) - (A.step i : ℝ)|

theorem payment_total (h : ∀ t, A.deficit t - A.deficit 0 ≤ r) (N : ℕ) :
    ∑ i ∈ range N, A.paid i ≤ 8*r := by
  let g (i : ℕ) := A.deficit (left (i+2))
  have hh (i : ℕ) : A.paid i = 8 * (g (i+1) - g i) := rfl
  simp_rw [hh]
  rw [← mul_sum, sum_range_sub]
  have hz : g 0 = A.deficit 0 := by simp [g,left]
  rw [hz]
  exact mul_le_mul_of_nonneg_left (h _) (by norm_num)

theorem shift_two (N : ℕ) :
    ∑ i ∈ range N, (A.mean (i+2) - A.mean i) ≤ 2*(d:ℝ) := by
  have he (i : ℕ) : A.mean (i+2) - A.mean i =
      (A.mean (i+2) - A.mean (i+1)) + (A.mean (i+1) - A.mean i) := by ring
  simp_rw [he]
  rw [sum_add_distrib, sum_range_sub (fun i => A.mean (i+1)), sum_range_sub]
  linarith only [(A.mean_mem (N+1)).2, (A.mean_mem N).2,
    (A.mean_mem (0+1)).1, (A.mean_mem 0).1]

theorem error_total (h : ∀ t, A.deficit t - A.deficit 0 ≤ r) (N : ℕ) :
    ∑ i ∈ range N, A.error i ≤ 64*d + 4224*r := by
  have he (i : ℕ) : A.error i ≤
      32 * (A.mean (i+2) - A.mean i + 16*A.paid i) + 16*A.paid i :=
    Classical.choose_spec (A.round_mean i).2
  apply (sum_le_sum (s := range N) (fun i _ => he i)).trans
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
  linarith only [A.payment_total h N, A.shift_two N]

private theorem mean_variation (h : ∀ t, A.deficit t - A.deficit 0 ≤ r) (N : ℕ) :
    ∑ i ∈ range N, |A.mean (i+3) - A.mean (i+2)| ≤ d + 256*r := by
  have hi (i : ℕ) : |A.mean (i+3) - A.mean (i+2)| ≤
      A.mean (i+3) - A.mean (i+2) + 32*A.paid (i+1) := by
    apply abs_le.mpr
    constructor <;> linarith only [(A.round_mean (i+1)).1, A.paid_nonneg (i+1)]
  apply (sum_le_sum (s := range N) (fun i _ => hi i)).trans
  rw [sum_add_distrib, sum_range_sub (fun i => A.mean (i+2)), ← mul_sum]
  have hb := A.payment_total h (N+1)
  rw [sum_range_succ'] at hb
  linarith only [hb, A.paid_nonneg 0, (A.mean_mem (N+2)).2, (A.mean_mem (0+2)).1]

/-- Cumulative variation also serves as a label for the affine pieces. -/
def variation (N : ℕ) := ∑ i ∈ range N, (A.step (i+1) - A.step i).natAbs

theorem variation_bound (h : ∀ t, A.deficit t - A.deficit 0 ≤ r) (N : ℕ) :
    (A.variation N : ℝ) ≤ 129*d + 8704*r := by
  have ht (i : ℕ) :
      ((A.step (i+1) - A.step i).natAbs : ℝ) ≤
        A.error (i+1) + |A.mean (i+3) - A.mean (i+2)| + A.error i := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    obtain ⟨hl,hu⟩ := abs_le.mp (le_refl (A.error i))
    obtain ⟨hl',hu'⟩ := abs_le.mp (le_refl (A.error (i+1)))
    obtain ⟨hm,hM⟩ := abs_le.mp (le_refl |A.mean (i+3) - A.mean (i+2)|)
    apply abs_le.mpr
    constructor <;> linarith only [hl,hu,hl',hu',hm,hM]
  rw [variation, Nat.cast_sum]
  apply (sum_le_sum (s := range N) (fun i _ => ht i)).trans
  rw [sum_add_distrib, sum_add_distrib]
  have h' := A.error_total h (N+1)
  rw [sum_range_succ'] at h'
  have hz : 0 ≤ A.error 0 := abs_nonneg _
  linarith only [h', hz, A.error_total h N, A.mean_variation h N]

end NoiseCurve
end EntropySlopes
