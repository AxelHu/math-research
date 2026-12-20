import SpectralSampling.Activity

/-!
# Charging all updates to the spectral tail

Index zero of the loss and information arrays denotes the empty record.
The argument uses only the update inequalities and the terminal decoding cost.
-/

namespace SpectralSampling
noncomputable section

variable {err loss paid : ℕ → ℝ}

def charge (err : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, phi (err (i+1))

theorem charge_mono (he : ∀ i, err i ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (charge err) := by
  intro u v huv
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono huv)
    (fun i _ _ => phi_nonneg (he (i+1)))

theorem charge_double (he : ∀ i, err i ∈ Set.Icc (0 : ℝ) 1)
    (ha : Antitone err) (n : ℕ) :
    charge err n + (n:ℝ)*phi (err (n+n)) ≤ charge err (n+n) := by
  unfold charge
  rw [Finset.sum_range_add]
  apply add_le_add_right
  have hs : (n:ℝ)*phi (err (n+n)) =
      ∑ _i ∈ Finset.range n, phi (err (n+n)) := by simp
  rw [hs]
  apply Finset.sum_le_sum
  intro i hi
  have hl := Finset.mem_range.mp hi
  exact phi_mono (he _).1 (ha (by omega)) (he _).2

/-- Cost of the completed stages plus a reserve for decoding the last record. -/
def reserve (paid loss : ℕ → ℝ) (j : ℕ) : ℝ :=
  paid j + 16384 * (2:ℝ)^j * phi (loss j)

theorem reserve_step (he : ∀ i, err i ∈ Set.Icc (0 : ℝ) 1)
    (hl : ∀ j, loss j ∈ Set.Icc (0 : ℝ) 1) (j : ℕ)
    (hnew : loss (j+1) ≤ err (2^j) + loss j / 8)
    (hc : paid (j+1) ≤ paid j + 2048*(2:ℝ)^j*phi (loss j)) :
    reserve paid loss (j+1) ≤ reserve paid loss j +
      32768*(2:ℝ)^j*phi (err (2^j)) := by
  have hs := phi_step (hl (j+1)) (he (2^j)) (hl j) hnew
  have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ)^j by positivity)
  unfold reserve
  rw [pow_succ]
  linarith

theorem reserve_bound (he : ∀ i, err i ∈ Set.Icc (0 : ℝ) 1)
    (ha : Antitone err) (hl : ∀ j, loss j ∈ Set.Icc (0 : ℝ) 1)
    (hp : paid 0 = 0)
    (hnew : ∀ j, loss (j+1) ≤ err (2^j) + loss j / 8)
    (hc : ∀ j, paid (j+1) ≤ paid j + 2048*(2:ℝ)^j*phi (loss j)) (J : ℕ) :
    reserve paid loss (J+1) ≤ 16384 + 65536 * charge err (2^J) := by
  have step (j : ℕ) := reserve_step he hl j (hnew j) (hc j)
  induction J with
  | zero =>
    have ht : phi (loss 0) ≤ 1 := by
      simpa only [phi_one] using phi_mono (hl 0).1 (hl 0).2 le_rfl
    have hs := step 0
    have hpos := phi_nonneg (he 1)
    simp only [reserve, hp, pow_zero, mul_one, zero_add] at hs
    simp only [reserve, pow_zero, charge, Finset.sum_range_one, zero_add]
    linarith
  | succ j ih =>
    have hd := charge_double he ha (2^j)
    rw [← Nat.mul_two, ← pow_succ, Nat.cast_pow, Nat.cast_ofNat] at hd
    have hs := step (j+1)
    rw [pow_succ (2:ℝ) j] at hs
    linarith

/-- The unconditional sum bound after the finite update and decoding estimates. -/
theorem block_bound {H : ℝ} {n : ℕ} (hn : 0 < n)
    (he : ∀ i, err i ∈ Set.Icc (0 : ℝ) 1)
    (ha : Antitone err) (hl : ∀ j, loss j ∈ Set.Icc (0 : ℝ) 1)
    (hp : paid 0 = 0)
    (hnew : ∀ j, loss (j+1) ≤ err (2^j) + loss j / 8)
    (hc : ∀ j, paid (j+1) ≤ paid j + 2048*(2:ℝ)^j*phi (loss j))
    (hdecode : ∀ j, H ≤ paid j + 4 + 16*n*phi (loss j)) :
    H ≤ 65536*(1 + charge err n) := by
  let J := Nat.log 2 n
  have hs := reserve_bound he ha hl hp hnew hc J
  have hlo : 2^J ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hhi : n < 2^(J+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hmul : 16*(n:ℝ) ≤ 16384 * (2:ℝ)^(J+1) := by
    have h : (n:ℝ) < (2:ℝ)^(J+1) := by exact_mod_cast hhi
    linarith [show (0:ℝ) ≤ n by positivity]
  have ht := mul_le_mul_of_nonneg_right hmul (phi_nonneg (hl (J+1)))
  unfold reserve at hs
  linarith [charge_mono he hlo, hdecode (J+1)]

end
end SpectralSampling
