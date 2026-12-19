import ConditionalPowers.OriginalWordWindow
import ConditionalPowers.OriginalPinSingleton
import Mathlib.Tactic
noncomputable section
open Set Metric MeasureTheory Real
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalPinParameterTest
open RealStopGeometry NormalizedWordOperator TransferStops OrdinaryStop PhysicalSimilarityCriterion
  StoppedAffineProduct LocalizedTail BandDeletion PhysicalBandDensity ClockComposition CylinderGain
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,MeasurableSpace (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)]
    [∀ i,SecondCountableTopology (T i)] {ι V:Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open OriginalWindowAverage BernoulliPrepend TubeGridLabels WindowLayer WindowIteration FirstGoodCylinders

open Filter
/-- A single first pin-stop band bound at every M gives the original nonlinear transfer test for a.e. pin of the restricted parameter law. Adaptive Grassmann windows are not needed. -/
theorem local_test [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] {X:Type*} [MeasurableSpace X]
    (basis:OrthonormalBasis ι ℝ V):
    ∃ (φ:SchwartzMap V ℝ) (g:SchwartzMap V ℂ),(∫ x,φ x)=1 ∧ HasCompactSupport (g:V→ℂ) ∧
      (∀ z,‖z‖<1/4 ∨ 1<‖z‖ → g z=0) ∧
      ∀ (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (v:Rect A)
      (L:∀ i,A i→T i→L[ℝ]T i) (b':∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i),
      (∀ i,Measurable (code i)) → (∀ i z,code i z=b' i (z 0)+L i (z 0) (code i (fun n=>z (n+1)))) →
      ∀ (d:∀ i,A i→ℝ) (pad:∀ i,A i),(∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) →
      ∀ (bmin:ℝ) (hm:0<bmin) (hdMin:∀ i a,bmin≤d i a),∀ R:ℝ,0≤R → (∀ z,‖eval code z‖≤R) →
      ∀ (ν:Measure X),ν univ≤1 → ∀ (A':Set X),(∀ᵐ a ∂ν,a∈A') →
      ∀ (F:X×(∀ i,T i)→V) (P:X→(∀ i,T i)→(∀ i,T i)→L[ℝ]V),Measurable F →
      ∀ (K r:ℝ),0≤K → 0<r →
      (∀ a∈A',∀ z∈rectangle v,∀ x∈ball (eval code z) r,HasFDerivAt (fun y=>F (a,y)) (P a x) x) →
      (∀ a∈A',∀ z∈rectangle v,∀ x∈ball (eval code z) r,‖P a x-P a (eval code z)‖≤K*‖x-eval code z‖) →
      let ξ:=(addressLaw p).map (eval code)
      (∃ (c₁ M₀:ℝ) (H:ℝ≥0∞),0<c₁ ∧ H<∞ ∧ ∀ M:ℝ,1≤M → M₀≤M → ∀ z∈rectangle v,∀ C∈frames L d pad,
        (∫⁻ x,bandNorm (dilated (𝓕⁻ (g:V→ℂ)) (M^2)) (ξ.map ((P x (eval code z)).comp C)) ∂ν)≤H*ENNReal.ofReal (M^(-c₁))) →
      ∀ δ:ℝ,0<δ → ∀ᵐ x ∂ν,Test p (fun i a y=>b' i a+L i a y) code v (fun y=>F (x,y)) d pad hm hdMin φ δ:=by
  classical
  obtain ⟨φ,g,K₀,M₀,hone,hK₀,hM₀,hg,hs,ww⟩:=OriginalWordWindow.choose (A:=A) (T:=T) (U:=X) basis
  refine ⟨φ,g,hone,hg,hs,?_⟩
  intro p _ v L b' code mc rec d pad hL bmin hm hdMin R hR hrad ν sub A' full F P mF K r hK hr hder hl ξ win δ hδ
  obtain ⟨c₁,Mmin,H,hc₁,hH,lin⟩:=win
  let NN:=fun (n:ℕ) (u:ℚ) (_:I)=>⌈time n u/bmin⌉₊
  let hN:=fun (n:ℕ) (u:ℚ)=>horizon hm d hdMin (time n u)
  let W:=fun (n:ℕ) (u:ℚ)=>TransferStops.read d (fun _=>time n u) (NN n u) (hN n u) pad
  let T':=fun n u=>gword (fun i a y=>b' i a+L i a y) (NN n u) pad
  let m:=fun n u (w:Words A (NN n u))=>addressLaw p ((W n u) ⁻¹' {w} ∩ rectangle v)
  let cost:=fun n u (a:X)=>∑ w:Words A (NN n u),m n u w*bandNorm (delta φ ((2:ℝ)^n)) (ξ.map (fun x=>F (a,T' n u w x)))
  let E':=K₀*ENNReal.ofReal (K*(2*R+1)^2)
  have htime (n:ℕ) (u:ℚ) (lt:(u:ℝ)<1/2):0≤time n u:=mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))
  have all (n:ℕ) (u:ℚ) (hu:(u:ℝ)<1/2):=
    ww (addressLaw p) (rectangle v) L b' code mc rec d pad hL R hR hrad n u (htime n u hu) (NN n u) (hN n u) F mF
  obtain ⟨c,u,hc,hpos,hu,hδ',ae⟩:=OriginalPinSingleton.select ν cost (fun n u _ hu=>(all n u hu).1.aemeasurable)
    δ r (2*R+1) c₁ Mmin hδ hr hc₁ H E' hH (ENNReal.mul_lt_top hK₀ ENNReal.ofReal_lt_top) (by
    intro n u hp hu large small AA
    let M:=AA^((u:ℝ)/2)
    have big:1≤M:=Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
    apply (all n u hu).2.2 ν sub A' full P K (H*ENNReal.ofReal (M^(-c₁))) hK
    · intro x hx z hz y hy;exact hder x hx z hz y (ball_subset_ball small.le hy)
    · intro x hx z hz y hy;exact hl x hx z hz y (ball_subset_ball small.le hy)
    · exact lin M big large)
  apply ae.mono;intro x hx
  refine ⟨c,1,{u},hc,?_,hx.mono fun n hn=>⟨u,Finset.mem_singleton_self _,?_⟩⟩
  · intro v hv;rw [Finset.mem_singleton.mp hv];exact ⟨hpos,hu,hδ'⟩
  · simpa only [ENNReal.coe_one,one_mul] using hn
#print axioms local_test
end ConditionalPowers.OriginalPinParameterTest
