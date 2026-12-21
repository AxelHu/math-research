import FourierEnvelopes.Weak
import Mathlib.Algebra.Order.BigOperators.Ring.Finset


/-!
# Grouping individual contributions at common frequencies
-/

namespace FourierEnvelopes

noncomputable section
open Finset
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
variable {f : A → B} {a : A → ℂ} {M K : ℝ}

def bin (f : A → B) (a : A → ℂ) (j : B) : ℂ := ∑ i with f i = j, a i

omit [Fintype B] in
theorem bin_sq (f : A → B) (a : A → ℂ) (j : B) :
    ‖bin f a j‖^2 ≤ (#{i | f i = j} : ℝ) * ∑ i with f i = j, ‖a i‖^2 := by
  have he := sum_mul_sq_le_sq_mul_sq (univ.filter (fun i => f i = j))
    (fun _ => (1 : ℝ)) (fun i => ‖a i‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans he

theorem bin_energy (f : A → B) (a : A → ℂ)
    (hf : ∀ j, (#{i | f i = j} : ℝ) ≤ M) :
    (∑ j, ‖bin f a j‖^2) ≤ M * ∑ i, ‖a i‖^2 := by
  rw [← sum_fiberwise _ f, mul_sum]
  refine sum_le_sum fun j _ => (bin_sq _ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (hf j) (sum_nonneg fun _ _ => sq_nonneg _)

theorem bin_count (f : A → B) (a : A → ℂ) (hM : 0 < M)
    (hf : ∀ j, (#{i | f i = j} : ℝ) ≤ M) (t : ℝ) (ht : 0 < t) :
    count (bin f a) t ≤ count a (t / M^2) := by
  let U := univ.filter fun i => t / M^2 < ‖a i‖^2
  have hsub : (univ.filter fun j => t < ‖bin f a j‖^2) ⊆ U.image f := by
    intro j hj
    by_contra h
    apply (not_le_of_gt (mem_filter.mp hj).2)
    have hs : ∀ i ∈ univ.filter (fun i => f i = j), ‖a i‖^2 ≤ t / M^2 := by
      intro i hi
      by_contra! h'
      exact h (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h'⟩, (mem_filter.mp hi).2⟩)
    calc
      _ ≤ _ := bin_sq f a j
      _ ≤ M * (∑ _i ∈ univ.filter (fun i => f i = j), t / M^2) :=
        mul_le_mul (hf j) (sum_le_sum hs) (sum_nonneg fun _ _ => sq_nonneg _) hM.le
      _ = M * ((#{i | f i = j} : ℝ) * (t / M^2)) := by simp
      _ ≤ M * (M * (t / M^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf j) (by positivity)) hM.le
      _ = t := by field_simp
  exact Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)

theorem Weak.bin (ha : Weak a K) (hM : 0 < M)
    (hf : ∀ j, (#{i | f i = j} : ℝ) ≤ M) :
    Weak (FourierEnvelopes.bin f a) (M^2*K) := by
  intro t ht
  calc
    _ ≤ t * count a (t / M^2) := mul_le_mul_of_nonneg_left (bin_count f a hM hf t ht) ht.le
    _ = M^2 * (t / M^2 * count a (t / M^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (ha _ (by positivity)) (sq_nonneg _)

end
end FourierEnvelopes
