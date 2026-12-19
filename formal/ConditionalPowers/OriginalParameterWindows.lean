import ConditionalPowers.WindowFrostman
import ConditionalPowers.WindowBudget
import Mathlib.Tactic
/-! Original Lemma 6.1 on Euclidean parameter laws: a finite positive-weight
decomposition, uniform thinness for every affine codimension-q plane, and
a power-saving bound on the genuine residual mass. The number of windows,
power saving and implicit constant are fixed before the first scale. -/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalParameterWindows
open TubeGridLabels WindowCell WindowLayer WindowIteration WindowBudget

/-- The initial parameter law is an actual Borel probability concentrated on a
bounded set. The Frostman condition is needed only for open balls of radius ≤ 1.
The statement uses half-open coordinate grid cells; no nesting is assumed. -/
theorem decompose {b q : ℕ} (_hq : 1 ≤ q) (_hqb : q ≤ b) (μ : Measure (E b))
    [IsProbabilityMeasure μ] (z : E b) (R : ℝ) (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, x ∈ closedBall z R)
    (C γ α : ℝ) (hα : 0 < α) (hαγ : α < γ/2)
    (hF : ∀ x r, 0 < r → r ≤ 1 → μ.real (ball x r) ≤ C*r^(((b-q:ℕ):ℝ)+γ)) :
    ∃ (L : ℕ) (c K : ℝ), 0<L ∧ 0<c ∧ 0≤K ∧ ∀ M : ℝ, 2 ≤ M →
      ∃ (a : ℕ → Layer b) (B : Set (E b)), MeasurableSet B ∧
        (∀ i < L, valid (a i) (b-q) (scale M i) α) ∧
        (∑ i ∈ Finset.range L, weight (a i)) ≤ (L:ℝ≥0∞) ∧
        μ = (∑ i ∈ Finset.range L, total (a i)) + μ.restrict B ∧
        μ.real B ≤ K * M^(-c) := by
  classical
  let d := b-q
  let s := (d:ℝ)+γ
  have hs : 0 ≤ s := by dsimp [s]; linarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨L,hL,hneg⟩ := negative_window b d α γ (by linarith)
  let U := (2*R+3)^b
  let V := (max C 1)*((b:ℝ)+2)^s
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (le_max_right _ _))
      (Real.rpow_nonneg (by positivity) _)
  refine ⟨L,-(exponent b d α γ L),U*(gridFactor b d)^L*V,hL,neg_pos.mpr hneg,
    mul_nonneg (mul_nonneg hU (pow_nonneg (gridFactor_nonneg b d) _)) hV,?_⟩
  intro M hM
  have hM' : 1 ≤ M := by linarith
  have hM0 : 0<M := by linarith
  obtain ⟨I,hI,hnI⟩ := WindowFrostman.first_grid z R M hR hM'
  obtain ⟨a,B,J,ha,hB,_hBS,hdec,hJ,hnJ⟩ := iterate (d:=d) μ M α hM' (closedBall z R)
    isClosed_closedBall.measurableSet I hI L
  refine ⟨a,B,hB,fun i hi => (ha i hi).1,?_,?_,?_⟩
  · exact (Finset.sum_le_sum (s:=Finset.range L) (fun i hi => (ha i (Finset.mem_range.mp hi)).2)).trans_eq (by simp)
  · simpa only [Measure.restrict_eq_self_of_ae_mem hsupp] using hdec
  · have hr : 0 < (scale M L)⁻¹ := inv_pos.mpr ((lt_of_lt_of_le zero_lt_one (scale_ge_one hM' L)))
    have hlast := WindowFrostman.bad_mass μ C s hs hF _ hr B J hJ
    have hP : 0 ≤ ∏ i ∈ Finset.range L, (gridFactor b d*(scale M i)^((d:ℝ)+α)) :=
      Finset.prod_nonneg fun i _ => mul_nonneg (gridFactor_nonneg b d)
        (Real.rpow_nonneg (le_trans zero_le_one (scale_ge_one hM' i)) _)
    have hterm : 0 ≤ V*((scale M L)⁻¹)^s := mul_nonneg hV (Real.rpow_nonneg hr.le _)
    change μ.real B ≤ (U*gridFactor b d^L*V)*M^(-(-exponent b d α γ L))
    rw [neg_neg]
    calc
      _ ≤ (J.card:ℝ)*(V*((scale M L)⁻¹)^s) := hlast
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hnJ.trans (mul_le_mul_of_nonneg_right hnI hP)) hterm
      _ = _ := cost M hM0 U V (gridFactor b d) α γ b d L

#print axioms decompose
end ConditionalPowers.OriginalParameterWindows
