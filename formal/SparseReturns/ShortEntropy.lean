import SparseReturns.LowDigits

/-!
# Arbitrarily inexpensive fixed blocks

No zero-entropy assumption is needed. A sequence of near returns
provides a cheap letter after one fixed multiplication. Repeating this
letter for sufficiently long hides the finite cost of that multiplication.
-/

open Real MeasureTheory Filter Topology TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {k : ℕ → ℕ} {t : ℕ → ℝ}

theorem short_entropy (h₂ : Invariant μ 2) (hk : ∀ j, 0 < k j)
    (ht : Tendsto t atTop atTop)
    (hc : Tendsto (fun j => μ.real (gridNear (t j) (k j))) atTop (𝓝 1))
    (b₀ : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℕ, b₀ ≤ b ∧ gridEntropy μ (2^b) ≤ ε*b := by
  obtain ⟨r,hr⟩ := exists_nat_gt (4/ε)
  have hrp : 0 < r := Nat.cast_pos (α:=ℝ) |>.mp (lt_trans (by positivity) hr)
  have hre : 4 < (r:ℝ)*ε := (div_lt_iff₀ he).mp hr
  obtain ⟨j,hj⟩ := (small_scaled_entropy (L:=2^r) (by positivity) ht hc).exists
  obtain ⟨n,hn⟩ := exists_nat_gt (gridEntropy μ (k j))
  let N := n+b₀
  have hN : gridEntropy μ (k j) ≤ N :=
    hn.le.trans (Nat.cast_le.mpr (Nat.le_add_right n b₀))
  have h₁ := coarser_grid (μ:=μ) (2^(r*N)) (hk j)
  rw [mul_comm _ (k j)] at h₁
  have h₂' := repeated_blocks h₂ (k j) r N
  refine ⟨r*N,(Nat.le_add_left b₀ n).trans (Nat.le_mul_of_pos_left N hrp),?_⟩
  rw [Nat.cast_mul]
  have hh := mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) N)
  have hu := mul_le_mul_of_nonneg_right hre.le (Nat.cast_nonneg (α:=ℝ) N)
  linarith

theorem fits_eventually {η : ℝ} (he : 0 < η) :
    ∀ᶠ T : ℝ in atTop, 8*T < η*side T := by
  have hu : Tendsto (fun x : ℝ => exp x / x) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  filter_upwards [hu.eventually_gt_atTop (16/η),eventually_ge_atTop (100:ℝ)] with T hq hT
  have h : (16:ℝ)*T < exp T*η := (div_lt_div_iff₀ he (by linarith)).mp hq
  have hm : exp T < (side T:ℝ)+1 := Nat.lt_floor_add_one _
  have hpos : 1 ≤ (side T:ℝ) := by exact_mod_cast side_pos hT
  nlinarith [mul_le_mul_of_nonneg_right (show exp T ≤ 2*side T by linarith) he.le]

end
end SparseReturns
