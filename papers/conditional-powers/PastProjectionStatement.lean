import ConditionalPowers.OriginalSimultaneousCaps
import ConditionalPowers.ProjectionInputs

noncomputable section
set_option maxHeartbeats 850000
open MeasureTheory Set Metric Real Finset
open scoped Classical
namespace ConditionalPowers.PastProjectionStatement
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator CompactFrameProducts DimensionSourceCap
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

/-- Lemma 2.1 for every actual past, without a frame or grid hypothesis. -/
theorem after_every_past (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (hp : ∀ i a, 0 < p i {a})
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin B:ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a) (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (D : Set ((∀ i,T i)→L[ℝ](J→ℝ))) (hD : IsCompact D) (s:ℝ)
    (dim:((∀ i,T i)→L[ℝ](J→ℝ))→ℝ) (hDim:∀ P∈D,s<dim P)
    (hl : LowerSemicontinuous dim)
    (hex : ∀ P : (∀ i,T i) →L[ℝ] (J → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (RealStopGeometry.eval code)).map P) (dim P)) :
    let μ := addressLaw p
    ∃ γ:ℝ,0<γ ∧ ∃ Cdel:ℝ,∃ Cball:ℝ→ℝ,0≤Cdel ∧ (∀ ρ,0≤Cball ρ) ∧
    ∀ (a:ℝ) (_:0≤a) (N:I→ℕ) (hN:∀ i x,a≤elapsed (d i) x (N i)) (z:Addr A),
      let W₀:=read d (fun _=>a) N hN pad
      let C₀:=W₀ ⁻¹' {W₀ z}
      let k:=fun i=>(W₀ z i).1.val
      let r:=fun i=>elapsed (d i) (z i) (k i)-a
      let F:=op L (exp a) N pad (W₀ z)
      0<μ.real C₀ → ∀ (j:ℝ) (_:0≤j) (N₁:I→ℕ) (hN₁:∀ i x,j-r i≤elapsed (d i) x (N₁ i)),
        let W₁:=read d (fun i=>j-r i) N₁ hN₁ pad
        let child:=W₁ ∘ ActualPastLaw.tail k
        let ν:=ProbabilityTheory.cond μ C₀
        ∃ bad:Finset (Words A N₁), ν.real (child ⁻¹' (bad:Set _))≤Cdel*exp (-γ*j) ∧
          ∀ (ρ:ℝ) (P) (_:P∈D) (y:J→ℝ) (hit:Finset (Words A N₁)),
            (∀ w∈hit,w∉bad ∧ (‖P (F (shift L b N₁ pad w))-y‖≤ρ*exp (-j) ∨
              ∃ x:Addr A,W₁ x=w ∧ ‖P (F (eval code x))-y‖≤ρ*exp (-j))) →
            ν.real (child ⁻¹' (hit:Set _))≤Cball ρ*exp (-s*j) := by
  obtain ⟨hv,hg⟩ := GridJump.source_inputs p hp L b code hE rec d hmin hd pad hL hr dim hl hex
  exact OriginalSimultaneousCaps.after_every_past p L b code hE rec d hL hmin hd hB hmax
    pad R hR hr D hD s dim hDim (closure (frames L d pad)) subset_closure
    (fun _ h _ => by rwa [closure_closure] at h) hv hg

#print axioms after_every_past
end ConditionalPowers.PastProjectionStatement
