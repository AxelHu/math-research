import SpectralSampling.Defect

/-!
# The dyadic obstruction to arbitrarily small positive displacements
-/

namespace SpectralSampling
noncomputable section

theorem dyadic_scale {J : ℕ} {d : ℝ} (hd : 0 < d)
    (hsmall : d ≤ 2/(3*(2:ℝ)^J)) :
    ∃ j ≥ J, 3*(2:ℝ)^j*d ≤ 2 ∧ 1 < 3*(2:ℝ)^j*d := by
  let x := 2 / (3*d)
  have hx : 0 < x := by unfold x; positivity
  have hl : (2:ℝ)^J ≤ x := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hsmall
    linarith
  let b := ⌊x⌋₊
  have hb : 2^J ≤ b := Nat.le_floor (by push_cast; exact hl)
  have hbpos : b ≠ 0 := (lt_of_lt_of_le (by positivity) hb).ne'
  let j := Nat.log 2 b
  have hj : J ≤ j := by
    have h := Nat.log_mono_right (b := 2) hb
    rwa [Nat.log_pow (by decide : 1 < 2)] at h
  have hlo : (2:ℝ)^j ≤ x := by
    have h : 2^j ≤ b := Nat.pow_log_le_self 2 hbpos
    exact le_trans (show (2:ℝ)^j ≤ (b:ℝ) by exact_mod_cast h) (Nat.floor_le hx.le)
  have hhi : x < (2:ℝ)^(j+1) := by
    have h : b < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
    have he := (Nat.floor_lt hx.le).mp h
    push_cast at he
    exact he
  unfold x at hlo hhi
  rw [le_div_iff₀ (by positivity)] at hlo
  rw [div_lt_iff₀ (by positivity), pow_succ] at hhi
  exact ⟨j,hj,by linarith,by linarith⟩

theorem positive_gap {d : ℝ} {J : ℕ} {W : ℕ → ℝ}
    (hd : 0 ≤ d) (hsmall : d ≤ 2/(3*(2:ℝ)^J))
    (hquad : ∀ m : ℕ, d ≤ (m:ℝ)*d^2 + 4*W m)
    (htail : ∀ j ≥ J, (2:ℝ)^j * W (2^j) < 1/18) :
    d = 0 := by
  by_contra hn
  obtain ⟨j,hj,hu,hl⟩ := dyadic_scale (lt_of_le_of_ne hd (Ne.symm hn)) hsmall
  have hx := hquad (2^j)
  push_cast at hx
  have he := mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ 2^j by positivity)
  have hp := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl.le)
  linarith [htail j hj]

variable {w θ : ℕ → ℝ}

/-- Once every dyadic conditional tail is small, a common zero displacement
occurs no later than the explicit period budget. -/
theorem period_from_tails {J : ℕ}
    (hw : ∀ i, 0 ≤ w i) (ht : HasSum w 1) (hb : boundedCoefficients w θ)
    (hsmall : ∀ j ≥ J, (2:ℝ)^j * tail w (2^j) < 1/18) :
    ∃ r, 0 < r ∧ r ≤ periodBudget (2^J) ∧ defect w θ r = 0 := by
  have hs : ((2^J:ℕ) : ℝ)*tail w (2^J) < 1/18 := by
    push_cast
    exact hsmall J le_rfl
  obtain ⟨r,hr,hL,h⟩ := short_shift hw ht θ (by positivity : 0 < 2^J) hs
  push_cast at h
  exact ⟨r,hr,hL,positive_gap (defect_nonneg hw) h (quadratic_bound hw ht hb hr) hsmall⟩

/-- Each nonperiodic row forces arbitrarily late large conditional tails. -/
theorem arbitrarily_late_obstruction
    (hw : ∀ i, 0 ≤ w i) (ht : HasSum w 1) (hb : boundedCoefficients w θ)
    (hn : ∀ r : ℕ, 0 < r → defect w θ r ≠ 0) (J : ℕ) :
    ∃ j ≥ J, 1/18 ≤ (2:ℝ)^j * tail w (2^j) := by
  by_contra! hs
  obtain ⟨r,hr,_,he⟩ := period_from_tails hw ht hb hs
  exact hn r hr he

end
end SpectralSampling
