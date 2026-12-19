import ConditionalPowers.OriginalGrassmannWindows
import ConditionalPowers.OriginalRawWindow
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 950000
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalUniformChartTube
open TubeGridLabels WindowCell WindowLayer WindowIteration FixedKernelFrame
variable {X W Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
open OriginalGrassmannOperator
local instance completeX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance completeK {k:ℕ} (P:X→L[ℝ]E k):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- Actual parameter subprobabilities for the raw matrix formulation of
Proposition 4.2, on compact Grassmann chart data of the specified ranks.
The same decomposition covers all frequencies, differentials and centers;
one true transverse chart is chosen before quantifying the frequencies. -/
theorem cap {b k q:ℕ} [MeasurableSpace (X→L[ℝ]E k)] [BorelSpace (X→L[ℝ]E k)]
    (H:W→L[ℝ]E k) (T:W→L[ℝ]Y) (coord:∀ w,H w=0 → T w=0 → w=0)
    (C:E b→L[ℝ](Y→L[ℝ]E k)) (hC:Surjective C)
    (D:Set (E b×(X→L[ℝ]W))) (hD:IsCompact D)
    (hRk:∀ z∈D,Module.finrank ℝ z.2.toLinearMap.range=q+k)
    (hSur:∀ z∈D,Surjective ((H+(C z.1).comp T).comp z.2))
    (Ω:Set (E k)) (hΩ:IsCompact Ω) (hθ:∀ θ∈Ω,θ≠0)
:
    ∃ G:ℝ≥0∞,G<∞ ∧ ∀ (M:ℝ),0<M → ∀ α:ℝ,∀ (a:Layer b),valid a (b-q) M α →
    ∀ j∈a.keys,∀ z∈D,z.1∈cell M⁻¹ j →
        let P:=(H+(C z.1).comp T).comp z.2
        let J:=T.comp z.2
        let σ:=(a.law j).map (fun x=> (C (M • (x-z.1))).comp J)
        σ univ≤1 ∧ (∀ᵐ V ∂σ,‖V‖≤‖C‖*((b:ℝ)+1)*‖J‖) ∧
         ∃ Tr:X→L[ℝ]Coord X (E k),(∀ w,‖Tr w‖=‖P.ker.orthogonalProjection w‖) ∧
         ∀ θ∈Ω,∀ y,σ.map (fun V=>Tr (V.adjoint θ)) (closedBall y M⁻¹)≤G*ENNReal.ofReal (M^(-α)) := by
  let re:((E b×(X→L[ℝ]W))×E k)→(E b×(X→L[ℝ]W)×E k):=fun w=>(w.1.1,w.1.2,w.2)
  let D':=re '' (D ×ˢ Ω)
  have compact:IsCompact D':=(hD.prod hΩ).image (show Continuous re from (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have all (w:E b×(X→L[ℝ]W)×E k) (hw:w∈D'):(w.1,w.2.1)∈D ∧ w.2.2∈Ω:=by obtain ⟨⟨z,v⟩,h,rfl⟩:=hw;exact h
  have hd:Module.finrank ℝ (E k)=k:=finrank_euclideanSpace_fin
  have hrk' (w:E b×(X→L[ℝ]W)×E k) (hw:w∈D'):Module.finrank ℝ w.2.1.toLinearMap.range=q+Module.finrank ℝ (E k):=by
    rw [hd];exact hRk (w.1,w.2.1) (all w hw).1
  have hsur' (w:E b×(X→L[ℝ]W)×E k) (hw:w∈D'):Surjective ((H+(C w.1).comp T).comp w.2.1):=hSur (w.1,w.2.1) (all w hw).1
  have hθ' (w:E b×(X→L[ℝ]W)×E k) (hw:w∈D'):w.2.2≠0:=hθ w.2.2 (all w hw).2
  let P:=fun z:E b×(X→L[ℝ]W)×(E k)=>(H+(C z.1).comp T).comp z.2.1
  let J:=fun z:E b×(X→L[ℝ]W)×(E k)=>T.comp z.2.1
  let g:=fun z:E b×(X→L[ℝ]W)×(E k)=>(P z,J z,z.2.2)
  let f:=fun z:E b×(X→L[ℝ]W)×(E k)=>op C (P z) (J z) z.2.2
  have hP:Continuous P:=(continuous_const.add ((C.continuous.comp continuous_fst).clm_comp continuous_const)).clm_comp (continuous_fst.comp continuous_snd)
  have hJ:Continuous J:=continuous_const.clm_comp (continuous_fst.comp continuous_snd)
  have hg:Continuous g:=hP.prodMk (hJ.prodMk (continuous_snd.comp continuous_snd))
  have hf:ContinuousOn f D':=fun z hz=>((continuousAt_op C (g z) (hsur' z hz)).comp hg.continuousAt).continuousWithinAt
  have rank:∀ A∈f '' D',Module.finrank ℝ A.toLinearMap.range=q:=by
    rintro A ⟨z,hz,rfl⟩
    have hr:=OriginalGrassmannChart.rank_tail z.2.1.toLinearMap H.toLinearMap T.toLinearMap (C z.1).toLinearMap coord (hsur' z hz)
    change Module.finrank ℝ (op C (P z) (J z) z.2.2).toLinearMap.range=q
    rw [OriginalGrassmannOperator.rank C hC (P z) (hsur' z hz) (J z) z.2.2 (hθ' z hz)]
    exact Nat.add_right_cancel (hr.trans (hrk' z hz))
  obtain ⟨G,hG,cap⟩:=OriginalAffineWindowTube.tube_cap (f '' D') (compact.image_of_continuousOn hf) q rank
  refine ⟨G,hG,?_⟩; intro M hM α a good j hj z hz hcell P₀ J₀ σ
  apply OriginalRawWindow.push P₀ (hSur z hz) C J₀ M hM j z.1 hcell (a.law j) (good j hj).2.1 (good j hj).2.2.1 Ω _
  intro θ ht y
  let v:=(z.1,z.2,θ)
  have hv:v∈D':=⟨(z,θ),⟨hz,ht⟩,rfl⟩
  have tube:=cap (f v) ⟨v,hv,rfl⟩ M hM (a.law j) (ENNReal.ofReal (M^(-α))) (by
    intro B hB rank'
    have dim:Module.finrank ℝ (E b)=b:=finrank_euclideanSpace_fin
    have hr:Module.finrank ℝ B.direction=b-q:=by omega
    simpa only [pow_two,mul_inv_rev] using (good j hj).2.2.2 (⟨B,hB,hr⟩:Plane b (b-q))) z.1 y
  have eq (x:E b):M • f v (x-z.1)=P₀.ker.subtypeL (P₀.ker.orthogonalProjection (((C (M • (x-z.1))).comp J₀).adjoint θ)):=by
    rw [←map_smul];exact OriginalGrassmannOperator.actual C P₀ (hSur z hz) J₀ _ _
  simpa only [eq] using tube
#print axioms cap
end ConditionalPowers.OriginalUniformChartTube
