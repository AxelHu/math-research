import ConditionalPowers.EuclideanTailCap
import ConditionalPowers.DimensionSourceCap
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 750000
open MeasureTheory Set Metric Real
open scoped ENNReal Classical
namespace ConditionalPowers.OriginalFramedTail
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap EuclideanTailCap
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
  {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- From the original strict projections and their cited dimension inputs
obtain *the same* physical tail for every center and every actual stopping
word. The final measures, Euclidean balls and missing mass are the exact
extended-real quantities used in Proposition 4.2. -/
theorem tail {k:ℕ} (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin:ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ] F) (D : Set (F→L[ℝ]E k)) (hD : IsCompact D) (s:ℝ) (hs:0≤s)
    (dim:((∀ i,T i)→L[ℝ](Fin k→ℝ))→ℝ) (hDim:∀ P∈D,s<dim ((supMap k).comp (P.comp emb)))
    (hinv:∀ P G,G∈closure (frames L d pad) → dim (P.comp G)=dim P) :
    let μ:=addressLaw p
    let ξ:=μ.map (eval code)
    UniformGridInput ξ dim →
    ∃ γ:ℝ,0<γ ∧ ∃ Cdel Cball:ℝ≥0∞,Cdel<∞ ∧ Cball<∞ ∧ ∀ M:ℝ,1≤M →
      ∃ τ:Measure (∀ i,T i),IsFiniteMeasure τ ∧ τ≤ξ ∧ 1-τ univ≤Cdel*ENNReal.ofReal (M^(-γ)) ∧
        ∀ P∈D,∀ (N:I→ℕ) (hN:∀ i x,log M≤elapsed (d i) x (N i)) (w:Words A N),
          (read d (fun _=>log M) N hN pad ⁻¹' {w}).Nonempty → ∀ y:E k,
          τ.map (fun x=>P (emb (frame L M N pad w x))) (closedBall y M⁻¹)≤Cball*ENNReal.ofReal (M^(-s)) := by
  classical
  intro μ ξ hGrid
  let obs:=fun P:F→L[ℝ]E k=>(supMap k).comp (P.comp emb)
  let C:=closure (frames L d pad)
  let A₀:=compose (obs '' D) C
  have hobs:Continuous obs:=by dsimp [obs];fun_prop
  have hA:IsCompact A₀:=CompactFrameProducts.compact _ _ (hD.image hobs) (NormalizedWordOperator.compact L d pad hL)
  have hbase:∀ Q∈obs '' D,s<dim Q := by rintro _ ⟨P,hP,rfl⟩;exact hDim P hP
  obtain ⟨γ,hγ,Cd,Cb,hCd,hCb,H⟩:=from_dimension p L b code hE rec d hL hmin hd pad R hR hr A₀ hA s 1 hs dim
    (test dim _ C hbase hinv) hinv hGrid
  refine ⟨γ,hγ,ENNReal.ofReal Cd,ENNReal.ofReal Cb,ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top,?_⟩
  intro M hM
  obtain ⟨τ,inst,hdom,hdel,hcap⟩:=H M hM
  letI:=inst
  refine ⟨τ,inst,hdom,EuclideanTailCap.deletion τ hCd hdel,?_⟩
  intro P hP N hN w hnon y
  obtain ⟨z,hz⟩:=hnon
  have he : read d (fun _=>log M) N hN pad z=w:=hz
  let G:=op L M N pad w
  have hG:G∈C:=subset_closure ⟨M,hM,N,hN,z,congrArg (op L M N pad) he.symm⟩
  have hop : (obs P).comp G∈A₀ := mem (Set.mem_image_of_mem _ hP) hG
  apply EuclideanTailCap.physical τ ((P.comp emb).comp G) y M⁻¹ _ Cb hCb
  simpa only [one_div] using hcap _ hop (supMap k y)
#print axioms tail
end ConditionalPowers.OriginalFramedTail
