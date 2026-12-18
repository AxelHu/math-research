import ConditionalPowers.ActualCopyTest
import ConditionalPowers.ProductHistory

/-! The tested atomic integral is literally the conditional
finite sum of next-block Gaussian potentials, including coincident
points and all original tuple weights. -/
noncomputable section
namespace ConditionalPowers.FiniteGaussianSum
open MeasureTheory Set Finset Metric DyadicEnergy NormalizedCopies ProductHistory ActualCopyTest
open scoped ENNReal NNReal RealInnerProductSpace
variable {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
theorem atomic_positive_integral [MeasurableSpace V] [BorelSpace V]
    (p : I→ℝ) (hp : ∀ i,0≤p i) (Z : I→V)
    (f : V→ℝ) (hf : ∀ x,0≤f x) :
    (∫⁻ x,ENNReal.ofReal (f x) ∂atomic (fun i=>ENNReal.ofReal (p i)) Z) =
      ENNReal.ofReal (∑ i,p i*f (Z i)) := by
  unfold atomic
  rw [lintegral_finset_sum_measure]
  simp only [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,
    ← ENNReal.ofReal_mul (hp _),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (hp i) (hf _))]

omit [Fintype I] [DecidableEq J] in
theorem gaussian_potential_after_step (m : ℕ→J→I→V)
    (n h : ℕ) (prev next : J→I) {s σ a : ℝ} (hσ : 0<σ) (y : V) :
    Real.exp (-a*‖(s/σ) • (y-normalizedPosition (m (n+h)) next)‖^2) =
    Real.exp (-a*dist (s • (y-normalizedPosition (m n) prev))
      (normalizedPosition (fun j i=>s • (m (n+h) j i-m n j (prev j))) next)^2/σ^2) := by
  rw [target_after_block m n h prev next s σ y, norm_smul_of_nonneg (inv_nonneg.mpr hσ.le),
    mul_pow, inv_pow, dist_eq_norm]
  congr 1
  ring

theorem conditional_gaussian_sum (q : J→I→ℝ)
    (m : ℕ→J→I→V) (n h : ℕ) (prev : J→I)
    {s σ a : ℝ} (hσ : 0<σ) (y : V) (B : ℝ) (hB : 0≤B) :
    let q' : (J→I)→ℝ := fun w=>∏ j,q j (w j)
    (∑ w,q' w*Real.exp (-a*‖(s/σ) • (y-normalizedPosition (m (n+h)) w)‖^2))≤B ↔
    ENNReal.ofReal (∑ w,q' w*Real.exp
       (-a*dist (s • (y-normalizedPosition (m n) prev))
        (normalizedPosition (fun j i=>s • (m (n+h) j i-m n j (prev j))) w)^2/σ^2))≤
      ENNReal.ofReal B := by
  dsimp only
  simp only [gaussian_potential_after_step m n h prev _ hσ y]
  exact (ENNReal.ofReal_le_ofReal_iff hB).symm

end ConditionalPowers.FiniteGaussianSum
