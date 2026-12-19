import MultiplicativeConvolutions.TaylorBandTransfer
import MultiplicativeConvolutions.ReachedBadMeasurability
/-! On a real original cylinder, replacing the true nonlinear pushforward by averaged affine pushforwards costs only M N exp(-2t); an exceptional section is charged its actual joint probability. -/
noncomputable section
namespace MultiplicativeConvolutions.TrueNonlinearCylinderBand
open MeasureTheory Set Filter
open MultiplicativeConvolutions.TaylorBandTransfer MultiplicativeConvolutions.PhysicalRepresentativeAverage
open MultiplicativeConvolutions.TrueRepresentativeMixture MultiplicativeConvolutions.RootRepresentativeDistance
open MultiplicativeConvolutions.TrueCylinderResampling MultiplicativeConvolutions.RepresentativeDiscard
open MultiplicativeConvolutions.TrueCylinderGeometry MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.ActualTaylorReadout MultiplicativeConvolutions.RootClockCylinders
open MultiplicativeConvolutions.MarkovBandNorm MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.ScaledBandTaylor MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.GlobalAnalyticSublevel
variable {I Y : Type*} [Fintype I] [MeasurableSpace Y] {q : ℕ} {m : I→ℕ} {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (b s : ∀ i,Fin (m i)→ℝ) (hAff : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
include hAff in
theorem actual_nonlinear (hs : ∀ i j,0<abs (s i j)) (hp : ∀ i j,0<μ i {j})
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K⊆Ω) (F : (I→ℝ)→Fin q→ℝ)
    (hF : AnalyticOnNhd ℝ F Ω) (hf : Measurable F) (ψ : SchwartzMap (EuclideanSpace ℝ (Fin q)) ℂ)
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    ∃ r M : ℝ,0<r ∧ 0≤M ∧ ∀ (t₀ : ℝ) (w₀ : Path m),
    let A := {w | key s ha hA t₀ w=key s ha hA t₀ w₀}
    let P:=condition (pathLaw μ) A
    (∀ w∈A,point C w∈K) → ∀ {t N H B : ℝ},t₀≤t → 0<N → Real.exp (-t)*diameter C≤r →
    ∀ S : Set (Path m×Y),MeasurableSet S →
    (∀ w∈A,bandNorm ((sourceLaw C μ).map (fun y=>approx F (point C w) (rootAffine C s ha hA t w y))) (scaledBand N ψ)
      ≤H+B*Q.real (Prod.mk w ⁻¹' S)) →
    bandNorm (P.map (fun w=>eucl (F (point C w)))) (scaledBand N ψ) ≤ H+B*(P.prod Q).real S+M*(N*Real.exp (-t)^2) := by
  let src:=sourceLaw C μ
  haveI : IsProbabilityMeasure (pathLaw μ):=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (μ i))))
  haveI : IsProbabilityMeasure src:=by change IsProbabilityMeasure (sourceLaw C μ);rw [←point_law];exact Measure.isProbabilityMeasure_map (point_continuous C).measurable.aemeasurable
  obtain ⟨r,M,hr,hM,hT⟩:=nonlinear_transfer (X:=Path m×(I→ℝ)) hΩ hK hKΩ F hF hf ψ (D:=diameter C)
  refine ⟨r,M,hr,hM,?_⟩
  intro t₀ w₀ A P hAK t N H B ht hN htiny S hS hlocal
  have hA₀ : MeasurableSet A:=(measurable_key s ha hA t₀) (measurableSet_singleton _)
  haveI : IsProbabilityMeasure P:=condition_probability _ _ (cell_positive μ s ha hA hp t₀ w₀).ne'
  have hmA : ∀ᵐ w ∂P,w∈A:=Measure.ae_smul_measure (ae_restrict_mem hA₀) _
  let x (z : Path m×(I→ℝ)):=point C z.1
  let y (z : Path m×(I→ℝ)):=rootAffine C s ha hA t z.1 z.2
  have hx : Measurable x:=(point_continuous C).measurable.comp measurable_fst
  have hy : Measurable y:=jointly_measurable C b s hAff ha hA t
  have hpk : ∀ᵐ z : Path m×(I→ℝ) ∂P.prod src,x z∈K:=
    (Measure.ae_prod_iff_ae_ae (hx hK.isClosed.measurableSet)).2 (hmA.mono (fun w hw=>Eventually.of_forall (fun _=>hAK w hw)))
  have hdist : ∀ᵐ z ∂P.prod src,‖y z-x z‖≤Real.exp (-t)*diameter C:=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le (hy.sub hx).norm measurable_const)).2 (Eventually.of_forall
      (fun w=>(fresh_mem C μ).mono (fun z hz=>close_to_rep C b s hAff ha hA hs t w z hz)))
  have htay:=hT (P.prod src) x y hx hy hpk hN (Real.exp_pos _).le htiny hdist
  let O (z:Path m×(I→ℝ)):=approx F (x z) (y z)
  have hO : Measurable O:=(measurable_approx F hf).comp (hx.prodMk hy)
  have hav:=original_average P src Q O hO S hS (scaledBand_continuous ψ) (scaledBand_integrable hN ψ)
    (scaledBand_bounded hN ψ) (hmA.mono hlocal)
  have hw : (P.prod src).map y=P.map (point C):=representative_law C μ b s hAff ha hA ht w₀
  let g:=fun v=>eucl (F v)
  have hg : Measurable g:=continuous_eucl.measurable.comp hf
  have he : P.map (fun w=>eucl (F (point C w)))=(P.prod src).map (fun z=>eucl (F (y z))):=by
    calc
      _ = (P.map (point C)).map g:=(Measure.map_map hg (point_continuous C).measurable).symm
      _ = ((P.prod src).map y).map g:=congrArg (fun n=>Measure.map g n) hw.symm
      _ = _:=Measure.map_map hg hy
  rw [he]
  exact htay.trans (add_le_add_left hav _)
end MultiplicativeConvolutions.TrueNonlinearCylinderBand
