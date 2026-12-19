import MovingExceptions.MovingCount

/-! The codimension estimate only needs a nondecreasing scalar loss
function whose first increment dominates every other increment. -/
namespace MovingExceptions

open Module Submodule

theorem loss_profile_count (Δ : ℕ → ℕ) (hm : Monotone Δ)
    (hi : ∀ j, Δ (j+1) ≤ Δ j + Δ 1) {n k p z z₀ w s j : ℕ}
    (hp : p < k) (hw : s ≤ w+k) (hk : k < s) (hz : z ≤ n)
    (cost : j + z ≤ k*z + p*(n-z+1) + z₀)
    (first : Δ w + z ≤ n) (stationary : Δ (w+p) + z₀ ≤ n) :
    j + Δ (s-1) + 1 ≤ k*n + k := by
  have hb (i a) : Δ (i+a) ≤ Δ i + a * Δ 1 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [← Nat.add_assoc,Nat.succ_mul]
      exact (hi (i+a)).trans (by omega)
  have h₁ := hm (show 1 ≤ w by omega)
  have h₂ := hm (show s-1 ≤ w+p+(k-p-1) by omega)
  have h₃ := hb (w+p) (k-p-1)
  have h₄ := Nat.mul_le_mul_left (k-p-1) (show Δ 1 ≤ n-z by omega)
  have he : (k-p-1)*(n-z) + p*(n-z) + (n-z) = k*(n-z) := by
    rw [← Nat.add_mul, ← Nat.succ_mul, show (k-p-1+p).succ = k by omega]
  have hn : k*(n-z) + k*z = k*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hz]
  rw [Nat.mul_add,Nat.mul_one] at cost
  omega

variable {ι W K E : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]

theorem moving_codimension (Δ : ℕ → ℕ) (hm : Monotone Δ)
    (hi : ∀ j, Δ (j+1) ≤ Δ j + Δ 1)
    (closed : ∀ x : K, IsIntegral ℝ x → ∃ y : ℝ, algebraMap ℝ K y = x)
    (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : Defect K D a J) {s v : ℕ}
    (hv : finrank K (rowSpace K D a) ≤ v)
    (hw : s ≤ v - finrank K (rowSpace K D a) + Fintype.card ι)
    (hk : Fintype.card ι < s)
    (price : ∀ U : Submodule K E, U ≤ rowSpace K D a →
      Δ (v - finrank K U) + finrank ℝ (preRows D U) ≤ finrank ℝ W) :
    finrank ℝ J + Δ (s-1) + 1 ≤ finrank ℝ (ι → W) + Fintype.card ι := by
  obtain ⟨U,hu,hp,hcost⟩ := moving_row_estimate closed D a J vel bad
  have hst := price U hu
  have hud := finrank_mono hu
  rw [show v - finrank K U = v - finrank K (rowSpace K D a) +
      (finrank K (rowSpace K D a) - finrank K U) by omega] at hst
  have hf := price _ le_rfl
  simpa [finrank_pi_fintype] using
    loss_profile_count Δ hm hi hp hw hk (preRows D (rowSpace K D a)).finrank_le hcost hf hst

end MovingExceptions
