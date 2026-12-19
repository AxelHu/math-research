import ConditionalPowers.FreshGridEntropy
import ConditionalPowers.RealUniformSurprise
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric Finset Real
open scoped Classical
namespace ConditionalPowers.ActualBlockEntropy
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  EntropyLower EntropyObservations EntropyFromLabels BlockGridGeometry
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {A T : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

/-- Fresh grid entropy transfers to the true conditional label mean
for successive geometric scales. The loss is dimension times log of
a fixed window width, independent of the time or length of the block.
Fresh input = original Bernoulli address law, not a simulated process. -/
theorem actual (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (m : ℝ) (hm : 0<m) (N : ℕ→I→ℕ) (hN : ∀ n i x,Real.log (m^n)≤elapsed (d i) x (N n i))
    (pad : ∀ i,A i) (R : ℝ) (hr : ∀ z,‖eval code z‖≤R) (Q : (∀ i,T i)→L[ℝ](J→ℝ)) (E K C : ℕ)
    (hc : ‖Q‖*R+1≤(C:ℝ)) (he : (m+1)*(‖Q‖*R)≤(E:ℝ)) :
    let μ := addressLaw p
    let W := fun n=>read d (fun _=>Real.log (m^n)) (N n) (hN n) pad
    ∀ (par : ∀ n,Words A (N (n+1))→Words A (N n)) (_ : ∀ n x,par n (W (n+1) x)=W n x)
      (n : ℕ) (i : Live μ W n),
      let v := fun x : Addr A=>m • Q (frame L (m^n) (N n) pad i.val (eval code x))
      let y := fun j : Words A (N (n+1))=>(m^(n+1)) • Q (shift L b (N (n+1)) pad j-shift L b (N n) pad i.val)
      let g := fun j=>observe E (y j)
      let e := prob μ W par n i
      entropy μ (observe K ∘ v) - (Fintype.card J:ℝ)*log (2*C+1) ≤
        ∑ j,e j*(-log (labelMass e (fun j=>g j.val) (g j.val))) := by
  classical
  intro μ W par hpar n i v y g e
  obtain ⟨z,hz,hrow⟩ := FreshTransitionRow.row p d (fun n _=>Real.log (m^n)) N hN pad par hpar n i
  change W n z=i.val at hz
  let u := prepend (fun a=>(i.val a).1.val) z
  let f := W (n+1) ∘ u
  have hf : Measurable f := (measurable_read _ _ _ _ _).comp (measurable_prepend _ _)
  change ∀ j:Live μ W (n+1),e j=μ.real (f ⁻¹' {j.val}) at hrow
  have hm' : ∀ i x,Real.log (m^n*m)≤elapsed (d i) x (N (n+1) i) := by simpa only [←pow_succ] using hN (n+1)
  have H (x:Addr A) : ‖v x-y (f x)‖≤‖Q‖*R ∧ ‖y (f x)‖≤(m+1)*(‖Q‖*R) := by
    have hh := TrueBlockGeometry.compare L b code rec d hL (m^n) m (pow_pos hm _) hm (N n) (N (n+1)) (hN n) hm' pad R hr Q z x
    dsimp only at hh
    simp only [←pow_succ] at hh
    change ‖m • Q (frame L (m^n) (N n) pad (W n z) (eval code x)) -
      m^(n+1) • Q (shift L b (N (n+1)) pad (W (n+1) (prepend (fun a=>(W n z a).1.val) z x))-shift L b (N n) pad (W n z))‖≤_ ∧
      ‖m^(n+1) • Q (shift L b (N (n+1)) pad (W (n+1) (prepend (fun a=>(W n z a).1.val) z x))-shift L b (N n) pad (W n z))‖≤_ at hh
    rwa [hz] at hh
  have hmap : Continuous (frame L (m^n) (N n) pad i.val) := continuous_pi (fun a=>
    continuous_const.smul ((ClockFrames.wordLinear (L a) (i.val a).1.val (complete (N n) pad i.val a)).continuous.comp (continuous_apply a)))
  have heval : Measurable (eval code) := measurable_pi_lambda _ fun a=>(hE a).comp (measurable_pi_apply a)
  have hv : Measurable v := ((Q.continuous.measurable.comp hmap.measurable).comp heval).const_smul m
  apply FreshGridEntropy.gain μ f hf (fun j=>0<weight μ W (n+1) j) e hrow
    (normalized μ W (fun _=>measurable_read _ _ _ _ _) par hpar n i) y v hv E K C
  · intro x a
    exact (norm_le_pi_norm (y (f x)) a).trans ((H x).2.trans he)
  · intro x
    exact (add_le_add (H x).1 le_rfl).trans hc
#print axioms actual
end ConditionalPowers.ActualBlockEntropy
