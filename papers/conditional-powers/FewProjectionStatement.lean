import ConditionalPowers.OriginalFewHistories
import ConditionalPowers.ProjectionInputs

noncomputable section
set_option maxHeartbeats 850000
open MeasureTheory Set Metric Real Finset
open scoped Classical
namespace ConditionalPowers.FewProjectionStatement
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
open PhysicalJointRows

open TrueStopHorizon HistoryConcentration

/-- Lemma 3.2 on the actual doubly conditioned laws. Both grid rates
and both frame equalities are consequences of the projection inputs. -/
theorem few (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) {k:ℕ} (S:Set (F→L[ℝ]E k)) (hS:IsCompact S)
    (ρ δ τ γ:ℝ) (hρ:0≤ρ) (hδ:0<δ) (hτ:0<τ) (hγ:0<γ)
    (hγτ:τ≤γ/8) (hρ':ρ≤γ/4*δ/8) (hτ':(k:ℝ)*τ≤γ/4*δ/8)
    (D₀:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (D₁:((∀ i,T i)→L[ℝ](Option (Fin k)→ℝ))→ℝ)
    (hD₀:∀ P∈S,(k:ℝ)-ρ<D₀ (((EuclideanTailCap.supMap k).comp P).comp emb))
    (hD₁:∀ P∈S,∀ v:F,‖v‖=1 → P v=0 →
      (k:ℝ)+δ<D₁ ((join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)).comp emb))
    (hl₀ : LowerSemicontinuous D₀)
    (hex₀ : ∀ P : (∀ i,T i) →L[ℝ] (Fin k → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (D₀ P))
    (hl₁ : LowerSemicontinuous D₁)
    (hex₁ : ∀ P : (∀ i,T i) →L[ℝ] (Option (Fin k) → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (D₁ P)) :
    let μ := addressLaw p
    ∃ J:ℝ,0<J ∧ ∃ c:ℝ,0<c ∧ ∃ C₀:ℝ,0≤C₀ ∧ ∀ P∈S,∀ M:ℝ,1≤M →
      ∀ (Nt:I→ℕ) (ht:∀ i x,log M≤elapsed (d i) x (Nt i)),
      let N:=⌊log M/J⌋₊
      let Tm:=read d (fun _=>log M) Nt ht pad
      let Z:=fun x=>emb (shift L b Nt pad (Tm x))
      let cell:=fun x=>StoppedFloorCells.tag (M • P (Z x))
      let W:=fun n=>read d (fun _=>time J n) (fun _=>⌈time J n/bmin⌉₊) (PhysicalSimilarityCriterion.horizon hmin d hd (time J n)) pad
      let θ:=fun x n=>ProbabilityTheory.cond (ProbabilityTheory.cond μ (cell ⁻¹' {cell x})) (W n ⁻¹' {W n x})
      let dirs:Type _ :={v:F // ‖v‖=1 ∧ P v=0}×ℝ
      let deficient:=fun x n=>∃ v:dirs,(3/4:ℝ)<(θ x n).real {y| |exp (time J n)*innerSL ℝ v.1.val (Z y)-v.2|≤(exp J)⁻¹}
      ∃ bad:Finset (Words A Nt),(∀ x,Tm x∈bad ↔ γ*N≤∑ n∈range N,bit (decide (deficient x n))) ∧
        μ.real (Tm ⁻¹' (bad:Set _))≤C₀*M^(-c) := by
  obtain ⟨hv₀,hg₀⟩ := GridJump.source_inputs p hp L b code hE rec d hmin hd pad hL hr D₀ hl₀ hex₀
  obtain ⟨hv₁,hg₁⟩ := GridJump.source_inputs p hp L b code hE rec d hmin hd pad hL hr D₁ hl₁ hex₁
  exact OriginalFewHistories.few p L b code hE rec d hL hmin hd hB hmax pad R hR hr
    emb S hS ρ δ τ γ hρ hδ hτ hγ hγτ hρ' hτ' D₀ D₁ hD₀ hD₁ (closure (frames L d pad)) subset_closure
    (fun _ h _ => by rwa [closure_closure] at h) hv₀ hv₁ hg₀ hg₁

#print axioms few
end ConditionalPowers.FewProjectionStatement
