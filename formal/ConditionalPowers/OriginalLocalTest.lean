import ConditionalPowers.OriginalWordWindow
import ConditionalPowers.OriginalOuterScales
import Mathlib.Tactic
noncomputable section
open Set Metric MeasureTheory Real
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalLocalTest
open RealStopGeometry NormalizedWordOperator TransferStops OrdinaryStop PhysicalSimilarityCriterion
  StoppedAffineProduct LocalizedTail BandDeletion PhysicalBandDensity ClockComposition CylinderGain
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,MeasurableSpace (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)]
    [∀ i,SecondCountableTopology (T i)] {ι V:Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open OriginalWindowAverage BernoulliPrepend TubeGridLabels WindowLayer WindowIteration FirstGoodCylinders

open Filter
/-- Local finite-list criterion on a source rectangle. The sufficient
input is a band estimate for *linear* differentials on the true windows;
the nonlinear word estimates, measurable weighted sum, dyadic scale
selection and almost-everywhere quantifiers are conclusions. -/
theorem local_test [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] {b:ℕ}
    (basis:OrthonormalBasis ι ℝ V):
    ∃ (φ:SchwartzMap V ℝ) (g:SchwartzMap V ℂ),(∫ x,φ x)=1 ∧ HasCompactSupport (g:V→ℂ) ∧
      (∀ z,‖z‖<1/4 ∨ 1<‖z‖ → g z=0) ∧
      ∀ (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (v:Rect A)
      (L:∀ i,A i→T i→L[ℝ]T i) (b':∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i),
      (∀ i,Measurable (code i)) → (∀ i z,code i z=b' i (z 0)+L i (z 0) (code i (fun n=>z (n+1)))) →
      ∀ (d:∀ i,A i→ℝ) (pad:∀ i,A i),(∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) →
      ∀ (bmin:ℝ) (hm:0<bmin) (hdMin:∀ i a,bmin≤d i a),∀ R:ℝ,0≤R → (∀ z,‖eval code z‖≤R) →
      ∀ (ν:Measure (E b)) [IsProbabilityMeasure ν] (A':Set (E b)),
      ∀ (F:E b×(∀ i,T i)→V) (P:E b→(∀ i,T i)→(∀ i,T i)→L[ℝ]V),Measurable F →
      ∀ (K r:ℝ),0≤K → 0<r →
      (∀ a∈A',∀ z∈rectangle v,∀ x∈ball (eval code z) r,HasFDerivAt (fun y=>F (a,y)) (P a x) x) →
      (∀ a∈A',∀ z∈rectangle v,∀ x∈ball (eval code z) r,‖P a x-P a (eval code z)‖≤K*‖x-eval code z‖) →
      let ξ:=(addressLaw p).map (eval code)
      (∃ (Lw:ℕ) (c₀ c₁ K₁:ℝ) (H:ℝ≥0∞),0<Lw ∧ 0<c₀ ∧ 0<c₁ ∧ 0≤K₁ ∧ H<∞ ∧
        ∀ S:ℝ,2≤S → ∃ (a:ℕ→Layer b) (B:Set (E b)),
        ν=(∑ i∈Finset.range Lw,total (a i))+ν.restrict B ∧ (∑ i∈Finset.range Lw,weight (a i))≤(Lw:ℝ≥0∞) ∧
        ν.real B≤K₁*S^(-c₀) ∧ ∀ i<Lw,∀ j∈(a i).keys,
        (a i).law j univ≤1 ∧ (∀ᵐ x ∂(a i).law j,x∈A') ∧
        ∀ z∈rectangle v,∀ C∈frames L d pad,
          (∫⁻ x,bandNorm (dilated (𝓕⁻ (g:V→ℂ)) ((scale S i)^2)) (ξ.map ((P x (eval code z)).comp C)) ∂(a i).law j)≤H*ENNReal.ofReal ((scale S i)^(-c₁))) →
      ∀ δ:ℝ,0<δ → ∀ᵐ x ∂ν,Test p (fun i a y=>b' i a+L i a y) code v (fun y=>F (x,y)) d pad hm hdMin φ δ:=by
  classical
  obtain ⟨φ,g,K₀,M₀,hone,hK₀,hM₀,hg,hs,ww⟩:=OriginalWordWindow.choose (A:=A) (T:=T) (U:=E b) basis
  refine ⟨φ,g,hone,hg,hs,?_⟩
  intro p _ v L b' code mc rec d pad hL bmin hm hdMin R hR hrad ν _ A' F P mF K r hK hr hder hl ξ win δ hδ
  obtain ⟨Lw,c₀,c₁,K₁,H,hLw,hc₀,hc₁,hK₁,hH,wwin⟩:=win
  let NN:=fun (n:ℕ) (u:ℚ) (_:I)=>⌈time n u/bmin⌉₊
  let hN:=fun (n:ℕ) (u:ℚ)=>horizon hm d hdMin (time n u)
  let W:=fun (n:ℕ) (u:ℚ)=>TransferStops.read d (fun _=>time n u) (NN n u) (hN n u) pad
  let T':=fun n u=>gword (fun i a y=>b' i a+L i a y) (NN n u) pad
  let m:=fun n u (w:Words A (NN n u))=>addressLaw p ((W n u) ⁻¹' {w} ∩ rectangle v)
  let cost:=fun n u (a:E b)=>∑ w:Words A (NN n u),m n u w*bandNorm (delta φ ((2:ℝ)^n)) (ξ.map (fun x=>F (a,T' n u w x)))
  let E':=K₀*ENNReal.ofReal (K*(2*R+1)^2)
  have htime (n:ℕ) (u:ℚ) (lt:(u:ℝ)<1/2):0≤time n u:=mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num)))
  have all (n:ℕ) (u:ℚ) (hu:(u:ℝ)<1/2):=
    ww (addressLaw p) (rectangle v) L b' code mc rec d pad hL R hR hrad n u (htime n u hu) (NN n u) (hN n u) F mF
  obtain ⟨c,hc,U,hu,ae⟩:=OriginalOuterScales.select ν Lw hLw δ r (2*R+1) hδ hr c₀ c₁ K₁ hc₀ hc₁ hK₁ M₀ H E' hM₀ hH (ENNReal.mul_lt_top hK₀ ENNReal.ofReal_lt_top) cost (fun n u _ hu=>(all n u hu).1.aemeasurable) (fun n u _ hu=>(all n u hu).2.1) (by
    intro S hS;obtain ⟨a,B,dec,w,l,lin⟩:=wwin S hS
    refine ⟨a,B,dec,w,l,?_⟩;intro i hi j hj n u _ hu AA heq small
    obtain ⟨sub,full,lin'⟩:=lin i hi j hj
    apply (all n u hu).2.2 ((a i).law j) sub A' full P K (H*ENNReal.ofReal ((scale S i)^(-c₁))) hK
    · intro x hx z hz y hy;exact hder x hx z hz y (ball_subset_ball small.le hy)
    · intro x hx z hz y hy;exact hl x hx z hz y (ball_subset_ball small.le hy)
    · intro z hz C hC;simpa only [heq] using lin' z hz C hC)
  apply ae.mono;intro x hx
  exact ⟨c,1,U,hc,hu,hx.mono fun n hn=>by obtain ⟨u,hu,hh⟩:=hn;exact ⟨u,hu,by simpa only [ENNReal.coe_one,one_mul] using hh⟩⟩
#print axioms local_test
end ConditionalPowers.OriginalLocalTest
