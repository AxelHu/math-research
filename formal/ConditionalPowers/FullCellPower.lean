import ConditionalPowers.OriginalFullPower
import ConditionalPowers.ConvolutionCellCap
import ConditionalPowers.ProjectionInputs

noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Metric Real Finset
open scoped Classical
namespace ConditionalPowers.FullCellPower
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
open PhysicalJointRows

open TrueStopHorizon HistoryConcentration

open StoppedActiveCells StoppedCellWeights NormalizedCopies PowerExpansion DyadicEnergy StoppedFloorCells
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe
/-- Proposition 3.1 at the literal conditional law. Condition first on
the given integer floor vector, then delete the same exceptional
prefixes in every cell. Convolve the resulting submeasure on the
orthogonal kernel in the ambient space, with no further scaling. -/
theorem flatten (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) {k l:ℕ} (hk:0<k) (hl:0<l) (hdim:Module.finrank ℝ F=k+l)
    (δ η:ℝ) (hδ:0<δ) (hη:0<η) (hηl:η≤l)
    (D₀:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (D₁:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hl₀ : LowerSemicontinuous D₀)
    (hex₀ : ∀ P : (∀ i,T i) →L[ℝ] (Fin k → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (D₀ P))
    (hl₁ : LowerSemicontinuous D₁)
    (hex₁ : ∀ P : (∀ i,T i) →L[ℝ] (Option (Fin k) → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (D₁ P)) :
    let μ := addressLaw p
    ∃ ρ:ℝ,0<ρ ∧ ∀ (S:Set (F→L[ℝ]E k)),IsCompact S → (∀ P∈S,Function.Surjective P) →
      (∀ P∈S,(k:ℝ)-ρ<D₀ (((EuclideanTailCap.supMap k).comp P).comp emb)) →
      (∀ P∈S,∀ v:F,‖v‖=1 → P v=0 → (k:ℝ)+δ<D₁ ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp emb)) →
      ∃ q:ℕ,0<q ∧ ∃ e:ℝ,0<e ∧ ∃ C₀:ℝ,0≤C₀ ∧ ∃ K:ℝ,0≤K ∧ ∀ P∈S,∀ M:ℝ,1≤M →
      ∀ (Nt:I→ℕ) (ht:∀ i x,log M≤elapsed (d i) x (Nt i)),
      let Tm:=read d (fun _=>log M) Nt ht pad
      let Z:=fun w=>emb (shift L b Nt pad w)
      let I₀:=fun x=>StoppedFloorCells.tag (M • P (Z (Tm x)))
      ∃ bad:Finset (Words A Nt),
        μ.real (Tm ⁻¹' (bad:Set _))≤C₀*M^(-e) ∧
        ∀ c : Fin k → ℤ, 0 < μ.real (I₀ ⁻¹' {c}) →
          let retained := ((ProbabilityTheory.cond μ (I₀ ⁻¹' {c})).restrict
            (Tm ⁻¹' (bad:Set _)ᶜ)).map (fun x => (P.ker.orthogonalProjection (Z (Tm x)) : F))
          ∀ y:F, CellPower.convolutionPower retained q (closedBall y M⁻¹) ≤
            ENNReal.ofReal (K*M^(-((l:ℝ)-η))) := by
  classical
  intro μ
  obtain ⟨hv₀,hg₀⟩ := GridJump.source_inputs p hp L b code hE rec d hmin hd pad hL hr D₀ hl₀ hex₀
  obtain ⟨hv₁,hg₁⟩ := GridJump.source_inputs p hp L b code hE rec d hmin hd pad hL hr D₁ hl₁ hex₁
  obtain ⟨ρ,hρ,H⟩ := OriginalFullPower.flatten p L b code hE rec d hL hmin hd hB hmax pad R hR hr
    emb hk hl hdim δ η hδ hη hηl D₀ D₁ (closure (frames L d pad)) subset_closure
    (fun _ h _ => by rwa [closure_closure] at h) hv₀ hv₁ hg₀ hg₁

  refine ⟨ρ,hρ,?_⟩
  intro S hS hs hD₀ hD₁
  obtain ⟨q,hq,e,he,C,hC,K,hK,hpow⟩ := H S hS hs hD₀ hD₁
  refine ⟨q,hq,e,he,C,hC,K,hK,?_⟩
  intro P hP M hM Nt ht Tm Z I₀
  obtain ⟨bad,hbad,hgood⟩ := hpow P hP M hM Nt ht
  refine ⟨bad,hbad,?_⟩
  exact CellPower.of_finite μ Tm (measurable_read _ _ _ _ _) P (hs P hP) hdim Z bad M q
    (ENNReal.ofReal (K*M^(-((l:ℝ)-η)))) hgood

#print axioms flatten
end ConditionalPowers.FullCellPower
