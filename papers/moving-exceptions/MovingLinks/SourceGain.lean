import MovingLinks.MatrixParameters
import ConditionalPowers.ProjectionPhysicalBand

/-! Discharge the matrix gain with the projection inputs. -/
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
theorem gain_from_projections {k : ℕ} (hk:0<k) (p : ∀ i,Measure (Letters i)) [∀ i,IsProbabilityMeasure (p i)]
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
    (Rσ : ℝ) (hRσ : 0≤Rσ)
    (hdim:k<Module.finrank ℝ F) (α:ℝ) (hα:0<α)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (joint:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hl : LowerSemicontinuous dim)
    (hex : ∀ P : (∀ i,T i) →L[ℝ] (Fin k → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (dim P))
    (hlJ : LowerSemicontinuous joint)
    (hexJ : ∀ P : (∀ i,T i) →L[ℝ] (Option (Fin k) → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (joint P))
    (hFull:∀ P∈D,dim ((EuclideanTailCap.supMap k).comp (P.comp emb))=k)
    (hStrict:∀ P∈D,∀ v:F,‖v‖=1 → P v=0 → (k:ℝ)<joint ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp emb)) :
    let μ:=addressLaw p
    let ξ:=μ.map (fun a:Addr Letters=>fun i=>code i (a i))
    ∃ c:ℝ,0<c ∧ ∃ H:ℝ≥0∞,H<∞ ∧ ∃ O:Set (F→L[ℝ]Target k),IsOpen O ∧ D⊆O ∧
      MatrixGain (ξ.map emb) (𝓕⁻ (g : Target k→ℂ)) Ω O Rσ α c H := by
  intro μ ξ
  obtain ⟨c,hc,H,hH,O,hO,hD',bound⟩ :=
    ProjectionPhysicalBand.raw hk p hp L b' code hE rec d hL hmin hd hB hmax pad R₀ hR₀
      hr emb R hR g hg Ω hΩ hΩR hgΩ D hD hOnto Rσ hRσ hdim 1 ENNReal.one_lt_top α hα
      dim joint hl hex hlJ hexJ hFull hStrict
  refine ⟨c,hc,H,hH,O,hO,hD',?_⟩
  intro P hP M hM σ _ hσ hb ht
  have hcap := bound P hP M hM σ hσ hb (fun θ hθ y => by
    rw [one_mul]
    exact ht θ hθ y)
  apply le_trans _ hcap
  apply lintegral_mono
  intro U
  dsimp only [band, ξ, μ]
  rw [Measure.map_map (P+M⁻¹ • U).continuous.measurable emb.continuous.measurable]

#print axioms gain_from_projections
end MovingLinks
