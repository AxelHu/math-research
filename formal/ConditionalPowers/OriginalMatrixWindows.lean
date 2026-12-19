import ConditionalPowers.OriginalAffineWindowTube
import ConditionalPowers.OriginalParameterWindows
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalMatrixWindows
open AffineTubeGrid TubeGridLabels WindowCell WindowLayer WindowIteration WindowBudget
variable {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
/-- The pieces of the *actual Frostman law*, simultaneously thin for every
dilated member of a compact rank-q family. No operator tests are needed
as input to the decomposition. The constants precede the first scale. -/
theorem decompose {b q:ℕ} (hq:1≤q) (hqb:q≤b) (S:Set (E b→L[ℝ]Y)) (hS:IsCompact S)
    (rank:∀ A∈S,Module.finrank ℝ A.toLinearMap.range=q)
    (μ:Measure (E b)) [IsProbabilityMeasure μ] (z:E b) (R:ℝ) (hR:0≤R)
    (hsupp:∀ᵐ x ∂μ,x∈closedBall z R) (C γ α:ℝ) (hα:0<α) (hαγ:α<γ/2)
    (hF:∀ x r,0<r → r≤1 → μ.real (ball x r)≤C*r^(((b-q:ℕ):ℝ)+γ)):
    ∃ (L:ℕ) (c K:ℝ) (U:ℝ≥0∞),0<L ∧ 0<c ∧ 0≤K ∧ U<∞ ∧ ∀ M:ℝ,2≤M →
      ∃ (a:ℕ→Layer b) (B:Set (E b)),MeasurableSet B ∧
        (∀ i<L,valid (a i) (b-q) (scale M i) α) ∧
        (∑ i ∈ Finset.range L,weight (a i))≤(L:ℝ≥0∞) ∧
        μ=(∑ i ∈ Finset.range L,total (a i))+μ.restrict B ∧ μ.real B≤K*M^(-c) ∧
        ∀ i<L,∀ j∈(a i).keys,∀ A∈S,∀ u:E b,∀ y:Y,
          (a i).law j {x|dist ((scale M i) • A (x-u)) y≤(scale M i)⁻¹}
            ≤U*ENNReal.ofReal ((scale M i)^(-α)) := by
  obtain ⟨U,hU,ht⟩:=OriginalAffineWindowTube.tube_cap S hS q rank
  obtain ⟨L,c,K,hL,hc,hK,hw⟩:=OriginalParameterWindows.decompose hq hqb μ z R hR hsupp C γ α hα hαγ hF
  refine ⟨L,c,K,U,hL,hc,hK,hU,?_⟩
  intro M hM
  obtain ⟨a,B,hB,hv,hwt,hd,hrem⟩:=hw M hM
  refine ⟨a,B,hB,hv,hwt,hd,hrem,?_⟩
  intro i hi j hj A hA u y
  have hpos:0<scale M i:=zero_lt_one.trans_le (scale_ge_one (by linarith) i)
  refine ht A hA (scale M i) hpos ((a i).law j) _ ?_ u y
  intro P hP hp
  have hf:Module.finrank ℝ (E b)=b:=finrank_euclideanSpace_fin
  have hr:Module.finrank ℝ P.direction=b-q:=by omega
  simpa only [pow_two,mul_inv_rev] using (hv i hi j hj).2.2.2 (⟨P,hP,hr⟩:Plane b (b-q))
#print axioms decompose
end ConditionalPowers.OriginalMatrixWindows
