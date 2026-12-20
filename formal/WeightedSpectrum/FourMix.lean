import WeightedSpectrum.FourBatch

/-! One common marginal after choosing either of two uniform codebooks
once for the complete sample. The codebooks may overlap. The entropy
bound uses the mass of a subset of paths in the product of the marginal. -/

noncomputable section
namespace WeightedSpectrum.Four.Batch
open Finset
open Affine (shannon duration divergence)

variable {T : Finset Label} {N : ℕ} (B C : Batch T N)

private theorem log_product {w : List Label} {q : Label → ℝ} (h : ∀ x ∈ w, 0 < q x) :
    0 < pathWeight q w ∧
      -Real.log (pathWeight q w) = pathCost (fun x => -Real.log (q x)) w := by
  induction w with
  | nil => simp [pathWeight, pathCost]
  | cons x w ih =>
    obtain ⟨hp, he⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    rw [pathWeight, List.map_cons, List.prod_cons, ← pathWeight,
      pathCost, List.map_cons, List.sum_cons, ← pathCost]
    exact ⟨mul_pos hx hp, by rw [Real.log_mul hx.ne' hp.ne', neg_add, he]⟩

theorem coding_bound {q : Label → ℝ} (h0 : ∀ x, 0 ≤ q x)
    (ht : ∑ x ∈ T, q x = 1) (hp : ∀ x, 0 < B.hits x → 0 < q x) :
    Real.log B.samples.card ≤ B.price (fun x => -Real.log (q x)) := by
  have hK := B.size_pos
  have hw : ∑ w ∈ B.samples, pathWeight q w ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg B.legal ?_).trans_eq (path_total ht N)
    intro w _ _
    refine List.prod_nonneg ?_
    exact fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact h0 x
  have hsum : ∑ w ∈ B.samples, (Real.log B.samples.card + 1 -
      B.samples.card * pathWeight q w) ≤
      ∑ w ∈ B.samples, pathCost (fun x => -Real.log (q x)) w := by
    refine sum_le_sum fun w hm => ?_
    obtain ⟨hpos,hlog⟩ := log_product (fun x hx => hp x (B.hits_pos hm hx))
    have hl := Real.log_le_sub_one_of_pos (mul_pos hK hpos)
    rw [Real.log_mul hK.ne' hpos.ne'] at hl
    linarith only [hl,hlog]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  rw [price, le_div_iff₀ hK]
  linarith only [hsum, mul_le_mul_of_nonneg_left hw hK.le]

def mixed (x : Label) : ℝ := (3/8 * B.hits x + 5/8 * C.hits x) / N

theorem mixed_nonneg (x : Label) : 0 ≤ B.mixed C x :=
  div_nonneg (add_nonneg (mul_nonneg (by norm_num) (B.hits_nonneg x))
    (mul_nonneg (by norm_num) (C.hits_nonneg x))) (Nat.cast_nonneg _)

theorem mixed_total (hn : 0 < N) : ∑ x ∈ T, B.mixed C x = 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  simp only [mixed, div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, B.total, C.total]
  field_simp
  ring

theorem mixed_sum (f : Label → ℝ) :
    ∑ x ∈ T, B.mixed C x * f x = (3/8 * B.price f + 5/8 * C.price f) / N := by
  simp only [mixed, div_mul_eq_mul_div, add_mul, mul_assoc]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum, B.avg, C.avg]

theorem mixed_entropy (hn : 0 < N) :
    (3/8 * Real.log B.samples.card + 5/8 * Real.log C.samples.card) / N ≤
      shannon T (B.mixed C) := by
  have ht := B.mixed_total C hn
  have h0 := B.mixed_nonneg C
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have hB := B.coding_bound h0 ht (fun x hx => div_pos
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hx)
      (mul_nonneg (by norm_num) (C.hits_nonneg x))) hN)
  have hC := C.coding_bound h0 ht (fun x hx => div_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (B.hits_nonneg x))
      (mul_pos (by norm_num) hx)) hN)
  have ha := B.mixed_sum C (fun x => -Real.log (B.mixed C x))
  simp only [mul_neg, sum_neg_distrib] at ha
  rw [shannon, ha]
  refine div_le_div_of_nonneg_right ?_ hN.le
  exact add_le_add (mul_le_mul_of_nonneg_left hB (by norm_num))
    (mul_le_mul_of_nonneg_left hC (by norm_num))

theorem mixed_divergence (p : Label → ℝ) :
    divergence T (B.mixed C) p =
      (3/8 * B.price (fun x => -Real.log (p x)) +
       5/8 * C.price (fun x => -Real.log (p x))) / N - shannon T (B.mixed C) := by
  rw [← mixed_sum, shannon, divergence]
  simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]
  ring

end WeightedSpectrum.Four.Batch
