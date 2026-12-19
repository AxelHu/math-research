import SharpChain.Sample

noncomputable section

namespace SharpChain

namespace Sample

open scoped Classical

variable {α : Type*}

theorem square_error {C S : Finset α} (hCS : C ⊆ S) {d : ℝ} (hc : (C.card : ℝ) ≤ d)
    {n k : ℝ} (hk : 0 ≤ k) (hn : n = k^2) (w a : α → ℝ) (m : ℝ) :
    2 * (n*m) * (∑ z ∈ C, (w z - n*a z)) ≤
      k * (∑ z ∈ S, (w z - n*a z)^2) + k*n*m^2*d := by
  have hb (z : α) :
      2 * (n*m) * (w z - n*a z) ≤ k*(w z - n*a z)^2 + k*n*m^2 := by
    rw [hn]
    linarith only [mul_nonneg hk (sq_nonneg (w z - k^2*a z - k*m))]
  have hs := Finset.sum_le_sum (s := C) fun z _ => hb z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_comm (C.card : ℝ)] at hs
  have he : ∑ z ∈ C, (w z - n*a z)^2 ≤ ∑ z ∈ S, (w z - n*a z)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hCS (fun _ _ _ => sq_nonneg _)
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left he hk)
    (mul_le_mul_of_nonneg_left hc (mul_nonneg
      (mul_nonneg hk (hn.symm ▸ sq_nonneg k)) (sq_nonneg _))))

theorem full_error {S : Finset α} {a : α → ℝ} {D : ℝ} (hD : ∑ z ∈ S, a z ^ 2 ≤ D)
    (w : α → ℝ) (n : ℝ) :
    ∑ z ∈ S, (w z - n * a z)^2 ≤
       (∑ z ∈ S, w z ^ 2) - 2*n * (∑ z ∈ S, w z * a z) + n^2 * D := by
  calc
    _ = ∑ z ∈ S, (w z ^ 2 - 2*n * (w z * a z) + n^2 * a z ^ 2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (sq_nonneg _))

theorem compare_cost {C S : Finset α} (hCS : C ⊆ S)
    {d : ℝ} (hc : (C.card : ℝ) ≤ d)
    {n k : ℝ} (hk : 0 ≤ k) (hn : n = k^2)
    {w a : α → ℝ} {D : ℝ} (hD : ∑ z ∈ S, a z ^ 2 ≤ D)
    (hw : ∑ z ∈ S, w z = n) {m : ℝ} (hm : 0 ≤ m)
    (hc' : m ≤ 1 - ∑ z ∈ C, a z) :
    n^2*m^2 - k*n*m^2*d - k*n^2*D ≤
       (∑ z ∈ S \ C, w z)^2 + k * (∑ z ∈ S, w z ^ 2)
          + (-2*k*n) * (∑ z ∈ S, w z * a z) := by
  have hp := square_error hCS hc hk hn w a m
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hp
  have hs : (∑ z ∈ S \ C, w z) + ∑ z ∈ C, w z = n :=
    (Finset.sum_sdiff hCS).trans hw
  have hnn : 0 ≤ n := hn.symm ▸ sq_nonneg k
  have h₁ : n*m - (∑ z ∈ S \ C, w z) ≤ (∑ z ∈ C, w z) - n * (∑ z ∈ C, a z) := by
    linarith only [hs, mul_le_mul_of_nonneg_left hc' hnn]
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (mul_nonneg
    (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hnn hm))).trans hp
  linarith only [h₂, mul_le_mul_of_nonneg_left (full_error hD w n) hk,
    sq_nonneg (n*m - ∑ z ∈ S \ C, w z)]

end Sample

end SharpChain
