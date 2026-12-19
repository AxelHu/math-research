import MovingExceptions.Price

/-! Without a bound on the increments of the loss, keep every possible
field rank p in the tangent estimate. All subtractions in the final
codimension condition have been moved to the opposite side. -/
namespace MovingExceptions
open Submodule Module

def ProfileBound (Δ : ℕ → ℕ) (s k b : ℕ) : Prop :=
  ∀ p < k, b+p ≤ (k-p-1)*Δ (s-k) + Δ (s-k+p)

theorem profile_arithmetic (Δ : ℕ → ℕ) (hm : Monotone Δ)
    {n k p z z₀ w s j b : ℕ}
    (bound : ProfileBound Δ s k b)
    (hp : p < k) (hw : s ≤ w+k) (hz : z ≤ n)
    (cost : j + z ≤ k*z + p*(n-z+1) + z₀)
    (first : Δ w + z ≤ n) (stationary : Δ (w+p) + z₀ ≤ n) :
    j + b ≤ k*n := by
  have ha := bound p hp
  have h₁ := hm (show s-k ≤ w by omega)
  have h₂ := hm (show s-k+p ≤ w+p by omega)
  have h₃ := Nat.mul_le_mul_left (k-p-1) (show Δ (s-k) ≤ n-z by omega)
  have he : (k-p-1)*(n-z) + p*(n-z) + (n-z) = k*(n-z) := by
    rw [← Nat.add_mul,← Nat.succ_mul,show (k-p-1+p).succ = k by omega]
  have hn : k*(n-z) + k*z = k*n := by rw [← Nat.mul_add,Nat.sub_add_cancel hz]
  rw [Nat.mul_add,Nat.mul_one] at cost
  omega

theorem one_profile (Δ : ℕ → ℕ) (s : ℕ) :
    ProfileBound Δ s 1 (Δ (s-1)) := by
  intro p hp
  have : p = 0 := by omega
  simp [this]

theorem two_profile (Δ : ℕ → ℕ) (s : ℕ) (hs : 2 < s) (hh : 1 ≤ Δ (s-1)) :
    ProfileBound Δ s 2 (min (2*Δ (s-2)) (Δ (s-1)-1)) := by
  intro p hp
  rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
  · simp only [Nat.sub_zero,Nat.add_zero]
    omega
  · rw [show s-2+1=s-1 by omega]
    omega

theorem two_profile_optimal (Δ : ℕ → ℕ) (s : ℕ) (hs : 2 < s) {b : ℕ}
    (h : ProfileBound Δ s 2 b) :
    b ≤ min (2*Δ (s-2)) (Δ (s-1)-1) := by
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  rw [show s-2+1=s-1 by omega] at h₁
  simp only [Nat.sub_zero,Nat.add_zero] at h₀
  omega

variable {ι W K E : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]

theorem profile_codimension (Δ : ℕ → ℕ) (hm : Monotone Δ)
    (closed : ∀ x : K, IsIntegral ℝ x → ∃ y : ℝ, algebraMap ℝ K y = x)
    (D : W →ₗ[ℝ] E) (a : ι → W) (J : Submodule ℝ (ι → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : Defect K D a J) {s v b : ℕ}
    (hv : finrank K (rowSpace K D a) ≤ v)
    (hw : s ≤ v - finrank K (rowSpace K D a) + Fintype.card ι)
    (bound : ProfileBound Δ s (Fintype.card ι) b)
    (price : ∀ U : Submodule K E, U ≤ rowSpace K D a →
      Δ (v - finrank K U) + finrank ℝ (preRows D U) ≤ finrank ℝ W) :
    finrank ℝ J + b ≤ finrank ℝ (ι → W) := by
  obtain ⟨U,hu,hp,hcost⟩ := moving_row_estimate closed D a J vel bad
  have hst := price U hu
  have hud := finrank_mono hu
  rw [show v - finrank K U = v - finrank K (rowSpace K D a) +
      (finrank K (rowSpace K D a) - finrank K U) by omega] at hst
  simpa [finrank_pi_fintype] using profile_arithmetic Δ hm bound hp hw
    (preRows D (rowSpace K D a)).finrank_le hcost (price _ le_rfl) hst

end MovingExceptions
