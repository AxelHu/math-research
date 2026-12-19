import MovingExceptions.Variations
import Mathlib.Data.Nat.Choose.Basic

/-! Discrete codimensions for both coefficient spaces. Put D = d+1.
An offset of zero counts forms, and an offset of one counts all
polynomials of degree at most D. -/
namespace MovingExceptions

def count (d offset j : ℕ) : ℕ := (j + d + offset).choose (d+1)

def loss (d offset r j : ℕ) : ℕ := count d offset r - count d offset (r-j)

theorem count_mono (d o : ℕ) : Monotone (count d o) := by
  intro i j h
  exact Nat.choose_le_choose _ (by omega)

theorem count_step (d o j : ℕ) :
    count d o (j+1) = (j+d+o).choose d + count d o j := by
  unfold count
  rw [show j+1+d+o = j+d+o+1 by omega, Nat.choose_succ_succ']

theorem loss_mono (d o r : ℕ) : Monotone (loss d o r) := by
  intro i j h
  unfold loss
  exact Nat.sub_le_sub_left (count_mono d o (show r-j ≤ r-i by omega)) _

/-- A step taken after any number of losses never costs more than the
first step. This version also handles an index above the ambient rank. -/
theorem loss_step (d o r j : ℕ) :
    loss d o r (j+1) ≤ loss d o r j + loss d o r 1 := by
  by_cases h : j < r
  · have h₁ := count_step d o (r-j-1)
    have h₂ := count_step d o (r-1)
    rw [show r-j-1+1 = r-j by omega, show r-j-1 = r-(j+1) by omega] at h₁
    rw [show r-1+1 = r by omega] at h₂
    have hm := Nat.choose_le_choose d (show r-(j+1)+d+o ≤ r-1+d+o by omega)
    unfold loss
    omega
  · have he : r-(j+1) = r-j := by omega
    unfold loss
    rw [he]
    exact Nat.le_add_right _ _

theorem loss_steps (d o r j a : ℕ) :
    loss d o r (j+a) ≤ loss d o r j + a * loss d o r 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc, Nat.succ_mul]
    exact (loss_step d o r (j+a)).trans (by omega)

theorem loss_in_rank (d o j r s : ℕ) (hj : j ≤ s) (hs : s ≤ r) :
    loss d o s j ≤ loss d o r j := by
  induction r, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have h₁ := count_step d o (r-j)
    have h₂ := count_step d o r
    have hm := Nat.choose_le_choose d (show r-j+d+o ≤ r+d+o by omega)
    unfold loss at ih ⊢
    rw [show r+1-j = r-j+1 by omega]
    omega

/-- Tangent dimension plus the claimed codimension does not exceed
ambient dimension. All quantities are natural numbers without signed
codimension or cancellations inside a truncated subtraction. -/
theorem codimension_bound {n k p z z₀ h w r s j d o : ℕ}
    (hp : p < k) (hw : s ≤ w+k) (hk : k < s)
    (hn : h + z = n)
    (cost : j + z ≤ k*z + p*(h+1) + z₀)
    (first : loss d o r w ≤ h) (stationary : loss d o r (w+p) + z₀ ≤ n) :
    j + loss d o r (s-1) + 1 ≤ k*n + k := by
  have h₁ := loss_mono d o r (show 1 ≤ w by omega)
  have h₂ := loss_mono d o r (show s-1 ≤ w+p+(k-p-1) by omega)
  have h₃ := loss_steps d o r (w+p) (k-p-1)
  have h₄ := Nat.mul_le_mul_left (k-p-1) (h₁.trans first)
  have he : (k-p-1)*h + p*h + h = k*h := by
    rw [← Nat.add_mul, ← Nat.succ_mul, show (k-p-1+p).succ = k by omega]
  rw [← hn,Nat.mul_add]
  rw [Nat.mul_add, Nat.mul_one] at cost
  omega

theorem count_one_forms (d : ℕ) : count d 0 1 = 1 := by
  simp [count, Nat.add_comm]

theorem count_one_all (d : ℕ) : count d 1 1 = d + 2 := by
  unfold count
  rw [show 1+d+1 = (d+1)+1 by omega,Nat.choose_succ_self_right]

theorem quadratic_pair_four : loss 1 1 4 (4-1) + 1 = 11 + 2 := by decide

open Module Submodule

variable {F K E Q W ι : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup Q] [Module K Q] [Module F Q] [IsScalarTower F K Q]
  [AddCommGroup E] [Module K E] [Module F E] [IsScalarTower F K E]
  [FiniteDimensional K E] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [Fintype ι]

/-- The same price for a rank stratum or a deficient tangent family.
Here w is the rank lost on the input test and s is the rounded
dimension for a rank stratum, or r for the full-rank test. -/
theorem polynomial_tangent_bound
    (closed : ∀ a : K, IsIntegral F a → ∃ b : F, algebraMap F K b = a)
    (B : Submodule F Q) [FiniteDimensional F B]
    (U V : Submodule K E) (huv : U ≤ V)
    (D : W →ₗ[F] E) (Z Z₀ : Submodule F W)
    (hZ : ∀ x, x ∈ Z ↔ D x ∈ V) (hZ₀ : ∀ x, x ∈ Z₀ ↔ D x ∈ U)
    (J : Submodule F (ι → W)) (f : J →ₗ[F] (E →ₗ[K] Q))
    (hz : ∀ b : J, f b = 0 → ∀ i, b.val i ∈ Z)
    (common : ∀ x ∈ V, x ∈ U ↔ ∀ b : J, f b x = 0)
    (right : ∀ b : J, (∀ x ∈ Z, f b (D x) = 0) → f b = 0)
    (image : ∀ b : J, ∀ x ∈ Z, f b (D x) ∈ B)
    {d o r s w : ℕ}
    (hp : finrank K V - finrank K U < Fintype.card ι)
    (hw : s ≤ w + Fintype.card ι) (hk : Fintype.card ι < s)
    (hn : finrank F B + finrank F Z = finrank F W)
    (first : loss d o r w ≤ finrank F B)
    (stationary : loss d o r (w + (finrank K V - finrank K U)) + finrank F Z₀ ≤ finrank F W) :
    finrank F J + loss d o r (s-1) + 1 ≤ finrank F (ι → W) + Fintype.card ι := by
  have cost := variation_count closed B U V huv D Z Z₀ hZ hZ₀ J f hz common right image
  simpa [finrank_pi_fintype] using codimension_bound hp hw hk hn cost first stationary

end MovingExceptions
