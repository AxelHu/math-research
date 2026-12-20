import EntropyTangents.Frequencies
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Orthogonal innovations and squared drift in the residue classes.
The ambient space can be any complex Hilbert space, in particular the
finite L² space of suffix words. -/

noncomputable section

namespace EntropyTangents

open Finset
open scoped InnerProductSpace

variable {ι E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem orthogonal_sum (s : Finset ι) (z : ι → E)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪z i, z j⟫_ℂ = 0) :
    ‖∑ i ∈ s, z i‖^2 = ∑ i ∈ s, ‖z i‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : ⟪z i, ∑ j ∈ s, z j⟫_ℂ = 0 := by
      rw [inner_sum]
      refine sum_eq_zero fun j hj => ho i (by simp) j (mem_insert_of_mem hj) ?_
      exact ne_of_mem_of_not_mem hj hi |>.symm
    rw [sum_insert hi, sum_insert hi, norm_add_sq (𝕜 := ℂ), hp,
      ih (fun k hk j hj h => ho k (mem_insert_of_mem hk) j (mem_insert_of_mem hj) h)]
    simp

omit [InnerProductSpace ℂ E] in
theorem sum_norm_capacity (s : Finset ι) (m : ι → E) {L : ℕ} (hL : s.card ≤ L) :
    ‖∑ j ∈ s, m j‖^2 ≤ L * ∑ j ∈ s, ‖m j‖^2 := by
  have hn := norm_sum_le s m
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => ‖m j‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (hcs.trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem class_moment (s : Finset ι) (z m : ι → E) {L : ℕ}
    (hL : s.card ≤ L)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪z i - m i, z j - m j⟫_ℂ = 0) :
    ‖∑ j ∈ s, z j‖^2 ≤ 2 * ∑ j ∈ s, ‖z j - m j‖^2 +
      2 * L * ∑ j ∈ s, ‖m j‖^2 := by
  let u := ∑ j ∈ s, (z j - m j)
  let v := ∑ j ∈ s, m j
  have hv : (∑ j ∈ s, z j) = u + v := by
    unfold u v
    rw [sum_sub_distrib, sub_add_cancel]
  have hbound : ‖v‖^2 ≤ L * ∑ j ∈ s, ‖m j‖^2 := sum_norm_capacity s m hL
  have hs : ‖u‖^2 = ∑ j ∈ s, ‖z j - m j‖^2 :=
    orthogonal_sum s (fun j => z j - m j) ho
  rw [hv]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- The bound charges J innovations and the sum of all digit costs.
The number of congruence classes does not occur on the right. -/
theorem partition_moment {α : Type*} [DecidableEq α]
    (s : Finset ι) (classes : Finset α) (key : ι → α)
    (z m : ι → E) {L : ℕ} {D : ℝ}
    (hk : ∀ j ∈ s, key j ∈ classes)
    (hL : ∀ a ∈ classes, (s.filter fun j => key j = a).card ≤ L)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪z i - m i, z j - m j⟫_ℂ = 0)
    (hv : ∀ i ∈ s, ‖z i - m i‖^2 ≤ 1)
    (hd : ∑ i ∈ s, ‖m i‖^2 ≤ 4*D) :
    (∑ a ∈ classes, ‖∑ j ∈ s with key j = a, z j‖^2) ≤
      2*(s.card : ℝ) + 8*L*D := by
  calc
    _ ≤ ∑ a ∈ classes,
        (2 * ∑ j ∈ s with key j = a, ‖z j - m j‖^2 +
         2 * L * ∑ j ∈ s with key j = a, ‖m j‖^2) := by
      refine sum_le_sum fun a ha => class_moment _ z m (hL a ha) ?_
      exact fun i hi j hj h => ho i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum,
        sum_fiberwise_of_maps_to hk, sum_fiberwise_of_maps_to hk]
      have hv' := sum_le_sum hv
      simp only [sum_const, nsmul_eq_mul, mul_one] at hv'
      linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) L)]

theorem Window.row_moment {p q ℓ h d i J : ℕ}
    (w : Window p q ℓ h d) (hi : i < d)
    (z m : ℕ → E) {D : ℝ}
    (ho : ∀ u ∈ range J, ∀ v ∈ range J, u ≠ v → ⟪z u - m u, z v - m v⟫_ℂ = 0)
    (hv : ∀ j ∈ range J, ‖z j - m j‖^2 ≤ 1)
    (hd : ∑ j ∈ range J, ‖m j‖^2 ≤ 4*D) :
    (∑ a ∈ range (p ^ depth q d),
      ‖∑ j ∈ range J with freq p q h i j % p ^ depth q d = a, z j‖^2) ≤
      2*(J : ℝ) + 8*((J / d + 1 : ℕ) : ℝ)*D := by
  have hp : 0 < p := lt_of_lt_of_le (by decide : 0 < 2) w.pmin
  simpa only [card_range] using partition_moment (range J) (range (p ^ depth q d))
    (fun j => freq p q h i j % p ^ depth q d) z m
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (pow_pos hp _)))
    (fun a _ => w.capacity hi J a) ho hv hd

end EntropyTangents
