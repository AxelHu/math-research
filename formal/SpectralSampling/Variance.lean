import SpectralSampling.Product

/-!
# Exact variance on a finite sample space

The same product space will carry the estimates of all coordinates.
Only distinct sample indices need to be independent.
-/

namespace SpectralSampling.Law
noncomputable section

variable {α : Type*} [Fintype α] (p : Law α) {n : ℕ}

theorem cavg_square (f : α → ℂ) :
    p.cavg (fun x => f x * starRingEnd ℂ (f x)) =
    (p.avg (fun x => ‖f x‖^2) : ℂ) := by
  simp only [cavg, avg, Complex.ofReal_sum, Complex.ofReal_mul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem mean_square_shift (f : α → ℂ) (z : ℂ) :
    p.avg (fun x => ‖f x - z‖^2) =
      p.avg (fun x => ‖f x‖^2) - ‖p.cavg f‖^2 + ‖p.cavg f - z‖^2 := by
  have h : p.avg (fun x => (f x * starRingEnd ℂ z).re) =
      (p.cavg f * starRingEnd ℂ z).re := by
    rw [← cavg_re]
    simp only [cavg, Finset.sum_mul, mul_assoc]
  simp only [Complex.sq_norm, Complex.normSq_sub]
  rw [avg_sub, avg_add, avg_const, avg_mul, h]
  ring

theorem variance_sum (f : α → ℂ) (hf : p.cavg f = 0) (n : ℕ) :
    (p.copies n).avg (fun x => ‖∑ i, f (x i)‖^2) =
      (n : ℝ) * p.avg (fun a => ‖f a‖^2) := by
  let F (i j : Fin n) (x : Fin n → α) := f (x i) * starRingEnd ℂ (f (x j))
  have cross (i j : Fin n) : (p.copies n).cavg (F i j) =
      if i = j then (p.avg (fun a => ‖f a‖^2) : ℂ) else 0 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      exact (p.single_coordinate i (fun a => f a * starRingEnd ℂ (f a))).trans
        (p.cavg_square f)
    rw [if_neg h]
    exact (p.separate_coordinates i j h f (fun a => starRingEnd ℂ (f a))).trans
      (by rw [hf, zero_mul])
  have he : (p.copies n).cavg (fun x => ∑ i, ∑ j, F i j x) =
      ((n : ℝ) * p.avg (fun a => ‖f a‖^2) : ℂ) := by
    simp only [cavg_sum, cross]
    simp
  have hsum (x : Fin n → α) :
      (∑ i, ∑ j, F i j x) =
        (∑ i, f (x i)) * starRingEnd ℂ (∑ i, f (x i)) := by
    simp only [F, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [hsum, cavg_square] at he
  exact_mod_cast he

def sampleMean (n : ℕ) (f : α → ℂ) (x : Fin n → α) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, f (x i)

theorem expectation_sampleMean (hn : 0 < n) (f : α → ℂ) :
    (p.copies n).cavg (sampleMean n f) = p.cavg f := by
  unfold sampleMean
  rw [cavg_mul, cavg_sum]
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [p.single_coordinate, hne]

theorem centered_sampleMean (hn : 0 < n) (f : α → ℂ) :
    (p.copies n).avg (fun x => ‖sampleMean n f x - p.cavg f‖^2) ≤
      p.avg (fun a => ‖f a‖^2) / n := by
  let g (a : α) := f a - p.cavg f
  have hg : p.cavg g = 0 := by
    unfold g
    rw [cavg_sub, cavg_const, sub_self]
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h (x : Fin n → α) :
      sampleMean n f x - p.cavg f = (n : ℂ)⁻¹ * ∑ i, g (x i) := by
    simp [g, sampleMean, Finset.sum_sub_distrib, mul_sub, hc]
  simp only [h, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [avg_mul, p.variance_sum g hg]
  have hle : p.avg (fun a => ‖g a‖^2) ≤ p.avg (fun a => ‖f a‖^2) := by
    unfold g
    rw [mean_square_shift]
    simp
  calc
    _ = p.avg (fun a => ‖g a‖^2) / n := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hle (by positivity)

theorem sampleMean_error (hn : 0 < n) (f : α → ℂ) (z : ℂ) :
    (p.copies n).avg (fun x => ‖sampleMean n f x - z‖^2) ≤
      p.avg (fun a => ‖f a‖^2) / n + ‖p.cavg f - z‖^2 := by
  have h := p.centered_sampleMean hn f
  rw [mean_square_shift, p.expectation_sampleMean hn] at h ⊢
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  exact add_le_add_left h _

end
end SpectralSampling.Law
