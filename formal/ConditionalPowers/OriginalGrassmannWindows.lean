import ConditionalPowers.OriginalGrassmannOperator
import ConditionalPowers.OriginalMatrixWindows
import Mathlib.Tactic
noncomputable section
open Function Set MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalGrassmannWindows
open OriginalGrassmannOperator TubeGridLabels WindowCell WindowLayer WindowIteration
variable {X W Y V:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local instance completeX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance completeV:CompleteSpace V:=FiniteDimensional.complete ℝ V
local instance completeY:CompleteSpace Y:=FiniteDimensional.complete ℝ Y
local instance completeK (P:X→L[ℝ]V):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- Sections 6.1–6.3: the original Frostman law supplies thin parameter
pieces for the actual perturbations in a Grassmann chart, uniformly over
a compact rectangle of centers, differentials, frames and frequencies.
The rank assumptions refer to R and P, never to the transverse test. -/
theorem decompose {b q:ℕ} (hq:1≤q) (hqb:q≤b) (H:W→L[ℝ]V) (T:W→L[ℝ]Y)
    (coord:∀ w,H w=0 → T w=0 → w=0) (C:E b→L[ℝ](Y→L[ℝ]V)) (hC:Surjective C)
    (D:Set (E b×(X→L[ℝ]W)×V)) (hD:IsCompact D)
    (hRk:∀ z∈D,Module.finrank ℝ z.2.1.toLinearMap.range=q+Module.finrank ℝ V)
    (hSur:∀ z∈D,Surjective ((H+(C z.1).comp T).comp z.2.1)) (hθ:∀ z∈D,z.2.2≠0)
    (μ:Measure (E b)) [IsProbabilityMeasure μ] (z₀:E b) (R:ℝ) (hR:0≤R)
    (hsupp:∀ᵐ x ∂μ,x∈closedBall z₀ R) (C₀ γ α:ℝ) (hα:0<α) (hαγ:α<γ/2)
    (hF:∀ x r,0<r → r≤1 → μ.real (ball x r)≤C₀*r^(((b-q:ℕ):ℝ)+γ)):
    ∃ (L:ℕ) (c K:ℝ) (U:ℝ≥0∞),0<L ∧ 0<c ∧ 0≤K ∧ U<∞ ∧ ∀ M:ℝ,2≤M →
      ∃ (a:ℕ→Layer b) (B:Set (E b)),MeasurableSet B ∧
        (∀ i<L,valid (a i) (b-q) (scale M i) α) ∧
        (∑ i∈Finset.range L,weight (a i))≤(L:ℝ≥0∞) ∧
        μ=(∑ i∈Finset.range L,total (a i))+μ.restrict B ∧ μ.real B≤K*M^(-c) ∧
        ∀ i<L,∀ j∈(a i).keys,∀ z∈D,
        let P:=(H+(C z.1).comp T).comp z.2.1
        let J:=T.comp z.2.1
        ∀ y:X,(a i).law j {x|dist (P.ker.subtypeL (P.ker.orthogonalProjection
          ((((C ((scale M i) • (x-z.1))).comp J).adjoint) z.2.2))) y≤(scale M i)⁻¹}
          ≤U*ENNReal.ofReal ((scale M i)^(-α)) := by
  let P:=fun z:E b×(X→L[ℝ]W)×V=>(H+(C z.1).comp T).comp z.2.1
  let J:=fun z:E b×(X→L[ℝ]W)×V=>T.comp z.2.1
  let g:=fun z:E b×(X→L[ℝ]W)×V=>(P z,J z,z.2.2)
  let f:=fun z:E b×(X→L[ℝ]W)×V=>op C (P z) (J z) z.2.2
  have hP:Continuous P:=(continuous_const.add ((C.continuous.comp continuous_fst).clm_comp continuous_const)).clm_comp (continuous_fst.comp continuous_snd)
  have hJ:Continuous J:=continuous_const.clm_comp (continuous_fst.comp continuous_snd)
  have hg:Continuous g:=hP.prodMk (hJ.prodMk (continuous_snd.comp continuous_snd))
  have hf:ContinuousOn f D:=fun z hz=>((continuousAt_op C (g z) (hSur z hz)).comp hg.continuousAt).continuousWithinAt
  have rank:∀ A∈f '' D,Module.finrank ℝ A.toLinearMap.range=q:=by
    rintro A ⟨z,hz,rfl⟩
    have hr:=OriginalGrassmannChart.rank_tail z.2.1.toLinearMap H.toLinearMap T.toLinearMap (C z.1).toLinearMap coord (hSur z hz)
    change Module.finrank ℝ (op C (P z) (J z) z.2.2).toLinearMap.range=q
    rw [OriginalGrassmannOperator.rank C hC (P z) (hSur z hz) (J z) z.2.2 (hθ z hz)]
    exact Nat.add_right_cancel (hr.trans (hRk z hz))
  obtain ⟨L,c,K,U,hL,hc,hK,hU,hw⟩:=OriginalMatrixWindows.decompose hq hqb (f '' D) (hD.image_of_continuousOn hf) rank μ z₀ R hR hsupp C₀ γ α hα hαγ hF
  refine ⟨L,c,K,U,hL,hc,hK,hU,?_⟩
  intro M hM
  obtain ⟨a,B,hB,hv,hwt,hd,hrem,ht⟩:=hw M hM
  refine ⟨a,B,hB,hv,hwt,hd,hrem,?_⟩
  intro i hi j hj z hz P₀ J₀ y
  have he (x:E b):(scale M i) • f z (x-z.1)=P₀.ker.subtypeL (P₀.ker.orthogonalProjection (((C ((scale M i) • (x-z.1))).comp J₀).adjoint z.2.2)):=by
    rw [←map_smul];exact actual C P₀ (hSur z hz) J₀ _ _
  simpa only [he] using ht i hi j hj (f z) ⟨z,hz,rfl⟩ z.1 y
#print axioms decompose
end ConditionalPowers.OriginalGrassmannWindows
