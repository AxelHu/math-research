import MovingLinks.AveragedPower
import MovingLinks.SourceGain

/-! From the original coding law to a common open neighborhood with
power decay of the average over source cylinders on every flat cell. -/
noncomputable section
namespace MovingLinks
open MeasureTheory Metric Set ConditionalPowers MovingExceptions.Strips
open scoped FourierTransform ENNReal
open TransferStops BernoulliPrepend PhysicalJointRows
variable {I : Type*} [Fintype I] [DecidableEq I] {Letters : I→Type*}
  [∀ i,Fintype (Letters i)] [∀ i,MeasurableSpace (Letters i)] [∀ i,MeasurableSingletonClass (Letters i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,FiniteDimensional ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
set_option maxHeartbeats 1200000 in
theorem original_cell {k : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i,Letters i→T i→L[ℝ] T i) (b' : ∀ i,Letters i→T i)
    (code : ∀ i,(ℕ→Letters i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i x,code i x=b' i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d : ∀ i,Letters i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin:0<bmin) (hd:∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,Letters i) (R₀ : ℝ) (hR₀ : 0≤R₀) (hr : ∀ a:Addr Letters,‖fun i=>code i (a i)‖≤R₀)
    (emb : (∀ i,T i)→L[ℝ] F)
    (R : ℝ) (hR : 0≤R)
    (g : SchwartzMap (Target k) ℂ) (hg : HasCompactSupport (g : Target k→ℂ))
    (Ω : Set (Target k)) (hΩ : MeasurableSet Ω) (hΩR : Ω⊆closedBall 0 R) (hgΩ : ∀ z,z∉Ω → g z=0)
    (D : Set (F→L[ℝ] Target k)) (hD : IsCompact D) (hOnto : ∀ P∈D,Function.Surjective P)
    [MeasurableSpace (F→L[ℝ]Target k)] [BorelSpace (F→L[ℝ]Target k)]
    (hdim:k<Module.finrank ℝ F)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hl : LowerSemicontinuous dim)
    (hex : ∀ P : (∀ i,T i) →L[ℝ] (Fin k → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (dim P))
    (hlJ : LowerSemicontinuous joint)
    (hexJ : ∀ P : (∀ i,T i) →L[ℝ] (Option (Fin k) → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (joint P))
    (hFull:∀ P∈D,dim ((EuclideanTailCap.supMap k).comp (P.comp emb))=k)
    (hStrict:∀ P∈D,∀ v:F,‖v‖=1 → P v=0 → (k:ℝ)<joint ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp emb))
    (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J Z : Type*) [Fintype J] [Fintype Z] (q : ℕ) (hq : 0 < q)
    (A B₁ h B₀ D₁ L₁ K τ J₁ K' η : ℝ) (hA : 0 ≤ A) (hlow : 0 < h)
    (hb : 0 ≤ B₀) (hd₁ : 0 ≤ D₁) (hl₁ : 0 ≤ L₁) (ht : 0 < τ) (hη : 0 < η)
    (hj : 0 ≤ J₁) (hk' : 0 ≤ K') (hlower : ∀ θ ∈ Ω, h ≤ ‖θ‖) :
    let ξ := (addressLaw p).map (fun a:Addr Letters => fun i => code i (a i))
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ≥0∞, C < ∞ ∧
    ∃ O : Set (F →L[ℝ] Target k), IsOpen O ∧ D ⊆ O ∧
      CellEstimate E J Z q A B₁ B₀ D₁ L₁ K τ J₁ K' η (ξ.map emb) (𝓕⁻ (g : Target k→ℂ)) O a C := by
  intro ξ
  have he : Measurable (fun a:Addr Letters => fun i => code i (a i)) :=
    measurable_pi_lambda _ fun i => (hE i).comp (measurable_pi_apply i)
  haveI : IsProbabilityMeasure ξ := Measure.isProbabilityMeasure_map he.aemeasurable
  haveI : IsProbabilityMeasure (ξ.map emb) :=
    Measure.isProbabilityMeasure_map emb.continuous.measurable.aemeasurable
  have hgm : Measurable (𝓕⁻ (g : Target k→ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ g).continuous.measurable
  have hgi : (∫⁻ z, ‖(𝓕⁻ (g : Target k→ℂ)) z‖ₑ) < ∞ := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ g).integrable.hasFiniteIntegral
  have hf : ∀ θ ∈ Ω, h ≤ ‖θ‖ ∧ ‖θ‖ ≤ R := fun θ hθ =>
    ⟨hlower θ hθ, by simpa using hΩR hθ⟩
  apply power E J Z q hq A B₁ R h B₀ D₁ L₁ K τ J₁ K' η hA hlow hb hd₁ hl₁ ht hη hgm hgi hf
  intro α hα
  exact gain_from_projections hk p hp L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀ hr emb
    R hR g hg Ω hΩ hΩR hgΩ D hD hOnto ((L₁*B₀+J₁)*B₀*K') (by positivity) hdim α hα dim joint
    hl hex hlJ hexJ hFull hStrict

#print axioms original_cell
end MovingLinks
