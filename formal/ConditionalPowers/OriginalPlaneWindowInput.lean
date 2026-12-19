import ConditionalPowers.OriginalGrassmannWindows
import ConditionalPowers.OriginalRawWindow
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 950000
open Set Function MeasureTheory Metric
open scoped ENNReal
namespace ConditionalPowers.OriginalPlaneWindowInput
open TubeGridLabels WindowCell WindowLayer WindowIteration FixedKernelFrame
variable {X W Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
local instance completeX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance completeK {k:ℕ} (P:X→L[ℝ]E k):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
/-- Actual parameter subprobabilities for the raw matrix formulation of
Proposition 4.2, on compact Grassmann chart data of the specified ranks.
The same decomposition covers all frequencies, differentials and centers;
one true transverse chart is chosen before quantifying the frequencies. -/
theorem decompose {b k q:ℕ} (hq:1≤q) (hqb:q≤b) [MeasurableSpace (X→L[ℝ]E k)] [BorelSpace (X→L[ℝ]E k)]
    (H:W→L[ℝ]E k) (T:W→L[ℝ]Y) (coord:∀ w,H w=0 → T w=0 → w=0)
    (C:E b→L[ℝ](Y→L[ℝ]E k)) (hC:Surjective C)
    (D:Set (E b×(X→L[ℝ]W))) (hD:IsCompact D)
    (hRk:∀ z∈D,Module.finrank ℝ z.2.toLinearMap.range=q+k)
    (hSur:∀ z∈D,Surjective ((H+(C z.1).comp T).comp z.2))
    (Ω:Set (E k)) (hΩ:IsCompact Ω) (hθ:∀ θ∈Ω,θ≠0)
    (μ:Measure (E b)) [IsProbabilityMeasure μ] (z₀:E b) (R:ℝ) (hR:0≤R)
    (hsupp:∀ᵐ x ∂μ,x∈closedBall z₀ R) (C₀ γ α:ℝ) (hα:0<α) (hαγ:α<γ/2)
    (hF:∀ x r,0<r → r≤1 → μ.real (ball x r)≤C₀*r^(((b-q:ℕ):ℝ)+γ)):
    ∃ (L:ℕ) (c K:ℝ) (G:ℝ≥0∞),0<L ∧ 0<c ∧ 0≤K ∧ G<∞ ∧ ∀ S:ℝ,2≤S →
      ∃ (a:ℕ→Layer b) (B:Set (E b)),MeasurableSet B ∧
        (∀ i<L,valid (a i) (b-q) (scale S i) α) ∧
        (∑ i∈Finset.range L,weight (a i))≤(L:ℝ≥0∞) ∧
        μ=(∑ i∈Finset.range L,total (a i))+μ.restrict B ∧ μ.real B≤K*S^(-c) ∧
        ∀ i<L,∀ j∈(a i).keys,∀ z∈D,z.1∈cell (scale S i)⁻¹ j →
        let M:=scale S i
        let P:=(H+(C z.1).comp T).comp z.2
        let J:=T.comp z.2
        let σ:=((a i).law j).map (fun x=> (C (M • (x-z.1))).comp J)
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
  obtain ⟨L,c,K,G,hL,hc,hK,hG,hw⟩:=OriginalGrassmannWindows.decompose (X:=X) (W:=W) (Y:=Y) (V:=E k) hq hqb H T coord C hC D' compact hrk' hsur' hθ' μ z₀ R hR hsupp C₀ γ α hα hαγ hF
  refine ⟨L,c,K,G,hL,hc,hK,hG,?_⟩;intro S hS
  obtain ⟨a,B,hB,hv,hwt,hdec,hrem,ht⟩:=hw S hS
  refine ⟨a,B,hB,hv,hwt,hdec,hrem,?_⟩
  intro i hi j hj z hz hcell M P J σ
  have hs:0<M:=zero_lt_one.trans_le (scale_ge_one (by linarith) i)
  refine OriginalRawWindow.push P (hSur z hz) C J M hs j z.1 hcell ((a i).law j) (hv i hi j hj).2.1 (hv i hi j hj).2.2.1 Ω _ ?_
  intro θ ht' y
  exact ht i hi j hj (z.1,z.2,θ) ⟨(z,θ),⟨hz,ht'⟩,rfl⟩ y
#print axioms decompose
end ConditionalPowers.OriginalPlaneWindowInput
