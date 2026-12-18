import ConditionalPowers.DyadicEnergy
import ConditionalPowers.NormalizedCopies
import ConditionalPowers.PowerExpansion

/-! The retained convolution is the original independent tuple law
restricted to tuples for which every copy was retained. It is
never renormalized; equal positions still carry all their labels. -/
noncomputable section
namespace ConditionalPowers.RetainedCopies
open MeasureTheory Metric Set Finset DyadicEnergy NormalizedCopies PowerExpansion
open scoped ENNReal
variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def keepWeight (p : I→ℝ≥0∞) (keep : I→Bool) (i : I) : ℝ≥0∞ :=
  if keep i then p i else 0

omit [Fintype I] in
theorem product_keep (p : I→ℝ≥0∞) (keep : I→Bool) {n : ℕ} (w : Fin n→I) :
    (∏ j,keepWeight p keep (w j)) =
      if ∀ j,keep (w j)=true then ∏ j,p (w j) else 0 := by
  classical
  by_cases h : ∀ j,keep (w j)=true
  · rw [if_pos h]
    simp only [keepWeight,h,if_true]
  · rw [if_neg h]
    push Not at h
    obtain ⟨j,hj⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [keepWeight,hj]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [BorelSpace V] in
theorem atomic_apply_finset_label (p : I→ℝ≥0∞) (Z : I→V)
    (S : Set V) (hS : MeasurableSet S) [DecidablePred (fun i=>Z i∈S)] :
    atomic p Z S=∑ i with Z i∈S,p i := by
  unfold atomic
  rw [Measure.finset_sum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.smul_apply,Measure.dirac_apply' _ hS,smul_eq_mul]
  by_cases hi : Z i∈S <;> simp [hi]

omit [InnerProductSpace ℝ V] in
/-- Exact endpoint ball probability for the retained finite-copy law. -/
theorem retained_ball_mass (p : I→ℝ≥0∞) (keep : I→Bool) (Z : I→V)
    (n : ℕ) (y : V) (r : ℝ) :
    atomic (fun w : Fin n→I=>∏ j,keepWeight p keep (w j)) (powerPosition Z) (closedBall y r) =
    ∑ w : Fin n→I with dist (powerPosition Z w) y≤r ∧ ∀ j,keep (w j)=true,∏ j,p (w j) := by
  classical
  simp_rw [product_keep]
  rw [atomic_apply_finset_label _ _ _ isClosed_closedBall.measurableSet,
    Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hi : dist (powerPosition Z w) y≤r <;> by_cases hk : ∀ j,keep (w j)=true <;>
    simp [Metric.mem_closedBall,hi,hk]

omit [Fintype I] [MeasurableSpace V] [BorelSpace V] in
theorem normalized_ball_rescale (Z : I→V) (n : ℕ) (hn : 0<n)
    (w : Fin n→I) (y : V) (r : ℝ) :
    dist (powerPosition Z w) y≤r ↔
      dist (normalizedPosition (fun (_ : Fin n) i=>Z i) w) ((Real.sqrt (n:ℝ))⁻¹ • y)≤
        (Real.sqrt (n:ℝ))⁻¹*r := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hR : 0<(Real.sqrt (n:ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hn')
  simp only [normalizedPosition,Fintype.card_fin,powerPosition,dist_eq_norm,← smul_sub,
    norm_smul_of_nonneg hR.le,mul_le_mul_iff_right₀ hR]

end ConditionalPowers.RetainedCopies
