import ExactProfiles.Inverse

/-! An explicit renewal bound from the tail budget alone. -/

noncomputable section
open Finset
namespace ExactProfiles.Renewal

variable {a W : ℕ → ℝ}

theorem inverse_mass (h0 : a 0 = 1) (ha : Summable (fun n => |a n|))
    (hi : Summable (fun n => |inverse a n|)) :
    (∑' i, inverse a i) = (∑' i, a i)⁻¹ := by
  have na : Summable (fun n => ‖a n‖) := by simpa only [Real.norm_eq_abs] using ha
  have ni : Summable (fun n => ‖inverse a n‖) := by simpa only [Real.norm_eq_abs] using hi
  apply eq_inv_of_mul_eq_one_right
  rw [na.of_norm.tsum_mul_tsum_eq_tsum_sum_range ni.of_norm
    (summable_mul_of_summable_norm na ni)]
  change ∑' n, conv a (inverse a) n = 1
  simp [convolution_inverse h0]

/-- Quantitative convergence of a renewal sequence. The coefficients
of the inverse, its summability and its total mass are derived here. -/
theorem renewal_from_tail {b u : ℕ → ℝ} {κ : ℝ}
    (hb : b 0 = 0) (hu : u 0 = 1)
    (hrec : ∀ n, u (n+1) = ∑ j ∈ range (n+1), b (j+1) * u (n-j))
    (ha : ∀ n, a n = 1 - ∑ j ∈ range (n+1), b j)
    (h0 : W 0 = 1) (hm : Monotone W)
    (hs : ∀ i j, W (i+j) ≤ W i * W j)
    (ht : Summable (fun i => |a (i+1)| * W (i+1)))
    (he : (∑' i, |a (i+1)| * W (i+1)) ≤ κ) (hk : κ < 1) (n : ℕ) :
    |u n - (∑' i, a i)⁻¹| ≤ (1-κ)⁻¹ / W (n+1) := by
  have h1 (i : ℕ) : 1 ≤ W i := h0 ▸ hm (Nat.zero_le i)
  have hw (i : ℕ) : 0 < W i := zero_lt_one.trans_le (h1 i)
  have hA : a 0 = 1 := by simpa [hb] using ha 0
  obtain ⟨hi, hD⟩ := inverse_estimate h0 (fun i => (hw i).le) hs ht he hk
  have hv : Summable fun i => |inverse a i| :=
    hi.of_nonneg_of_le (fun _ => abs_nonneg _) fun i =>
      le_mul_of_one_le_right (abs_nonneg _) (h1 i)
  have hav : Summable fun i => |a i| := by
    apply (summable_nat_add_iff 1).mp
    exact ht.of_nonneg_of_le (fun _ => abs_nonneg _) fun i =>
      le_mul_of_one_le_right (abs_nonneg _) (h1 (i+1))
  have hsi : Summable (inverse a) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hv
  rw [← inverse_mass hA hav hv]
  exact renewal_weighted_error b u a (inverse a) W _ hb hu hrec ha
    (convolution_inverse hA) hsi hi hD hm hw n

end ExactProfiles.Renewal
