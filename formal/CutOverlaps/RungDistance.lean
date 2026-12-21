import CutOverlaps.RungPath

/-! The distance-band index disappears from the
geometric weights. Only the early cut-off remains. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer

def reserve (B s b T : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ Ico b T, cap B s k*f k

theorem reserve_nn (B s b T : ℕ) {f : ℕ → ℝ} (nn : ∀ k, 0 ≤ f k) :
    0 ≤ reserve B s b T f :=
  sum_nonneg fun k _ => mul_nonneg (cap_nn B s k) (nn k)

theorem reserve_mono (B s b T : ℕ) {f g : ℕ → ℝ} (le : ∀ k, f k ≤ g k) :
    reserve B s b T f ≤ reserve B s b T g :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le k) (cap_nn B s k)

variable {E : Type*} [PseudoMetricSpace E] {s t b T B : ℕ}

theorem absorb (a : ℕ → E) (old : b ≤ t) (valid : s ≤ t+B)
    (f : ℕ → ℝ) (high : ∀ k, jump a k ≤ f k) :
    ratio s t * energy a t T ≤ reserve B s b T f := by
  have sub : Ico t T ⊆ Ico b T :=
    fun _ hk => mem_Ico.mpr ⟨old.trans (mem_Ico.mp hk).1,(mem_Ico.mp hk).2⟩
  rw [energy,mul_sum]
  refine le_trans ?_ (reserve_mono B s b T high)
  unfold reserve
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ =>
    mul_nonneg (cap_nn B s k) (sq_nonneg _)))
  exact le_of_eq (sum_congr rfl fun k hk => by
    have le := (mem_Ico.mp hk).1
    rw [←mul_assoc,product,cap,if_pos (by omega : s ≤ k+B)])

theorem summed (a d : ℕ → E) (old : b ≤ t) (valid : s ≤ t+B)
    (stop : t ≤ T) (same : a t = d t)
    (large : 1/8 < (2:ℝ)^t * dist (a T) (d T))
    (f g : ℕ → ℝ) (high : ∀ k, jump a k ≤ f k) (other : ∀ k, jump d k ≤ g k) :
    (2:ℝ)^s * dist (a T) (d T) ≤
      32*reserve B s b T f + 32*reserve B s b T g := by
  have l := absorb (T := T) a old valid f high
  have r := absorb (T := T) d old valid g other
  linarith only [settle a d stop same large s,l,r]

end CutOverlaps.Dictionary.Transfer
