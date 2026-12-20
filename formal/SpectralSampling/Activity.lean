import SpectralSampling.Rounding

/-!
# Entropy charged to the probability of a nonzero output
-/

namespace SpectralSampling
noncomputable section
open Real

def phi (v : ℝ) : ℝ := v * (1 - log v)

theorem phi_zero : phi 0 = 0 := by simp [phi]

theorem phi_one : phi 1 = 1 := by simp [phi]

variable {u v x : ℝ}

theorem le_phi (h : x ∈ Set.Icc (0 : ℝ) 1) : x ≤ phi x := by
  have hl := log_nonpos h.1 h.2
  unfold phi
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h.1 hl]

theorem phi_nonneg (h : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ phi x :=
  h.1.trans (le_phi h)

theorem phi_tangent (hx : 0 ≤ x) (hv : 0 < v) :
    phi x ≤ v - x * log v := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [phi_zero] using hv.le
  have he := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hv h)) hx
  rw [log_div hv.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at he
  unfold phi
  linarith

theorem phi_mono (hx : 0 ≤ x) (h : x ≤ v) (hv : v ≤ 1) : phi x ≤ phi v := by
  rcases (hx.trans h).eq_or_lt with h0 | h0
  · have he : x = v := by linarith
    exact he ▸ le_rfl
  have hl := log_nonpos h0.le hv
  have hm := mul_le_mul_of_nonpos_right h hl
  have ht := phi_tangent hx h0
  calc
    _ ≤ _ := ht
    _ ≤ phi v := by unfold phi; linarith

theorem phi_add (hu : 0 ≤ u) (hv : 0 ≤ v) :
    phi (u+v) ≤ phi u + phi v := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simp [phi_zero]
  rcases hv.eq_or_lt with h' | h'
  · subst v
    simp [phi_zero]
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log h (le_add_of_nonneg_right hv)) hu
  have h₂ := mul_le_mul_of_nonneg_left (log_le_log h' (le_add_of_nonneg_left hu)) hv
  unfold phi
  linarith

theorem phi_eighth (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    phi (x/8) ≤ (7/16) * phi x := by
  have hlog : log 8 ≤ 5/2 := by
    have h₁ := log_le_sub_one_of_pos (show (0:ℝ) < 3/2 by norm_num)
    have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < 4/3 by norm_num)
    have he : log 8 = 3 * (log (3/2) + log (4/3)) := by
      rw [← log_mul (by norm_num) (by norm_num), show (8:ℝ) = (3/2 * (4/3))^3 by norm_num,
        log_pow]
      norm_num
    linarith
  rcases hx.1.eq_or_lt with he | hp
  · subst x
    simp [phi_zero]
  have h := le_phi hx
  unfold phi at *
  rw [log_div hp.ne' (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left hlog hp.le]

theorem phi_step (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (h : x ≤ u + v/8) : phi x ≤ phi u + (7/16)*phi v := by
  by_cases hle : u + v/8 ≤ 1
  · exact (phi_mono hx.1 h hle).trans
      ((phi_add hu.1 (by linarith [hv.1])).trans (add_le_add_right (phi_eighth hv) _))
  have he := phi_mono hx.1 hx.2 le_rfl
  rw [phi_one] at he
  linarith [le_phi hu, le_phi hv, hv.1]

namespace Law

variable {α : Type*} [Fintype α]

def entropy (p : Law α) : ℝ := ∑ x, -p.weight x * log (p.weight x)

/-- Bound the entropy of the marginal output. The inactive letter is index zero. -/
theorem five_entropy (p : Law (Fin 5)) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (h : 1 - p.weight 0 ≤ 4 * v) : p.entropy ≤ 4 * phi v := by
  have hsum := p.total
  rw [Fin.sum_univ_five] at hsum
  have h₀ := phi_tangent (p.nonneg 0) (show (0:ℝ) < 1 by norm_num)
  rw [log_one] at h₀
  have h₁ (i : Fin 5) (hi : i ≠ 0) : phi (p.weight i) ≤ v - p.weight i * log v := by
    rcases hv.1.eq_or_lt with he | he
    · subst v
      have hp : p.weight i = 0 := by
        have hsub : ∑ j ∈ ({i, 0} : Finset (Fin 5)), p.weight j ≤ ∑ j, p.weight j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => p.nonneg j)
        simp only [Finset.sum_insert (show i ∉ ({0} : Finset (Fin 5)) by simpa using hi), Finset.sum_singleton, p.total] at hsub
        linarith [p.nonneg i]
      simp [hp, phi_zero]
    exact phi_tangent (p.nonneg i) he
  have hs := mul_le_mul_of_nonpos_right h (log_nonpos hv.1 hv.2)
  have he := congrArg (fun a => a * log v) hsum
  rw [entropy, Fin.sum_univ_five]
  unfold phi at *
  linarith [h₁ 1 (by decide), h₁ 2 (by decide), h₁ 3 (by decide), h₁ 4 (by decide)]

end Law
end
end SpectralSampling
