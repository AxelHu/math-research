import SmoothImages.Herbst

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

open Set

variable {p X : ι → ℝ} {V L u : ℝ}

/-- On a finite space a bound for the entropy of all exponential tilts yields
a centered moment estimate, with no loss of constant. -/
theorem herbst (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hu : |u| ≤ L)
    (he : ∀ a : ℝ, |a| ≤ L →
      functional p (fun i => exp (a * X i)) ≤ V * a ^ 2 * mgf p X a) :
    log (mgf p X u) ≤ u * (∑ i, p i * X i) + V * u ^ 2 := by
  let f (s : ℝ) := log (mgf p X (s * u))
  let g (s : ℝ) := first p X (s * u) / mgf p X (s * u) * u
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have h₁ := (mgf_deriv p X (s * u)).log (mgf_pos hp hs X (s * u)).ne'
    have h₂ := (hasDerivAt_id' s).mul_const u
    simpa only [f, g, Function.comp_def, one_mul] using h₁.comp s h₂
  have h0 : f 0 = 0 := by simp [f, mgf, hs]
  have hineq (s : ℝ) (h : s ∈ Ioc (0 : ℝ) 1) :
      s * g s - f s ≤ V * u ^ 2 * s ^ 2 := by
    have hsu : |s * u| ≤ L := by
      rw [abs_mul, abs_of_pos h.1]
      exact (mul_le_of_le_one_left (abs_nonneg u) h.2).trans hu
    have hb := he (s * u) hsu
    rw [functional_mgf] at hb
    have hpos := mgf_pos hp hs X (s * u)
    dsimp [g, f]
    field_simp
    linarith
  have h := ray_bound hd h0 hineq
  simp only [f, g, zero_mul, one_mul, show mgf p X 0 = 1 by simp [mgf, hs],
    show first p X 0 = ∑ i, p i * X i by simp [first], div_one] at h
  rw [mul_comm u]
  exact h

def centered (p : ι → ℝ) (i : ι) := -log (p i) - entropy p

theorem mean_centered (hs : ∑ i, p i = 1) : ∑ i, p i * centered p i = 0 := by
  simp only [centered, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, hs, one_mul, entropy, sub_self]

/-- A local entropy inequality and a range bound suffice for all real tilts. -/
theorem concentrated_of_entropy (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hV : 0 ≤ V) (hb : ∀ i, |centered p i| ≤ V * L)
    (he : ∀ a : ℝ, |a| ≤ L →
      functional p (fun i => exp (a * centered p i)) ≤ V * a ^ 2 * moment p a) :
    Concentrated p V := by
  intro t
  change mgf p (centered p) t ≤ _
  by_cases ht : |t| ≤ L
  · rw [← log_le_iff_le_exp (mgf_pos hp hs _ _)]
    have h := herbst (X := centered p) hp hs ht he
    rwa [mean_centered hs, mul_zero, zero_add] at h
  · have ht' := le_of_not_ge ht
    calc
      _ ≤ ∑ i, p i * exp (V * t ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hp i).le
        rw [exp_le_exp]
        calc
          t * centered p i ≤ |t * centered p i| := le_abs_self _
          _ = |t| * |centered p i| := abs_mul _ _
          _ ≤ |t| * (V * |t|) := mul_le_mul_of_nonneg_left
            ((hb i).trans (mul_le_mul_of_nonneg_left ht' hV)) (abs_nonneg _)
          _ = V * t ^ 2 := by rw [← mul_assoc, mul_comm |t| V, mul_assoc, ← sq, sq_abs]
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

end SmoothImages
