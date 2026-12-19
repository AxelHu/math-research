import ConditionalPowers.ActualBlockEntropy
import ConditionalPowers.TrueBallWindows
import ConditionalPowers.RealAddressFlags
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Set Metric Finset Real
open scoped Classical
namespace ConditionalPowers.OriginalGridCap
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  EntropyLower EntropyObservations EntropyFromLabels BlockGridGeometry LabelNetGeometry

variable {I J F : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype F] {A T : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

/-- The geometric-block conclusion of Lemma 2.1 from the cited lower
entropy of the actual fresh input in the actual incoming frames. A single
discard of WHOLE original product prefixes works for the entire finite
net before choosing the test map and ball. No stochastic kernel, mean,
surprise, conditional information or admissibility certificate is an
input. -/
theorem geometric (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin : ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a)
    (m : ℝ) (hm : 1≤m) (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (Q : F→(∀ i,T i)→L[ℝ](J→ℝ)) (KP : ℝ) (hQ : ∀ c,‖Q c‖≤KP) (u δ D : ℝ) (hδ : 0<δ)
    (E K C Wsize : ℕ) (hc : KP*R+1≤(C:ℝ)) (he : (m+1)*(KP*R)≤(E:ℝ)) (hw : 2*R+KP*R+D≤(Wsize:ℝ)) :
    let μ := addressLaw p
    let B := ((2*Wsize+1)^Fintype.card J:ℕ)
    ∃ κ : ℝ,0<κ ∧ ∀ (N : ℕ→I→ℕ) (hN : ∀ n i x,log (m^n)≤elapsed (d i) x (N n i)),
      let W := fun n=>read d (fun _=>log (m^n)) (N n) (hN n) pad
      ∀ Nlast : ℕ,
      (∀ c n,n<Nlast → ∀ i:Live μ W n,
        let v := fun x : Addr A=>m • Q c (frame L (m^n) (N n) pad i.val (eval code x))
        u+δ+(Fintype.card J:ℝ)*log (2*C+1)≤entropy μ (observe K ∘ v)) →
      ∃ bad : Finset (Live μ W Nlast),μ.real (WholePrefixDeletion.event W Nlast bad)≤
        (Fintype.card F:ℝ)*exp (-κ*Nlast) ∧
        ∀ (c:F) (P : (∀ i,T i)→L[ℝ](J→ℝ)) (_ : ‖P‖≤KP) (_ : ‖Q c-P‖≤m⁻¹) (y:J→ℝ),
        (μ.restrict (WholePrefixDeletion.event W Nlast bad)ᶜ).real {x|m^Nlast*‖P (eval code x)-y‖≤D}≤
          exp (-((u-log B)*Nlast)) := by
  classical
  intro μ B
  have hm0 : 0<m := zero_lt_one.trans_le hm
  let time := fun (n:ℕ) (_:I)=>log (m^n)
  have inc (n:ℕ) (i:I) : time (n+1) i=time n i+log m := by
    dsimp only [time];rw [pow_succ,Real.log_mul (pow_ne_zero _ hm0.ne') hm0.ne']
  have ord (n:ℕ) (i:I) : time n i≤time (n+1) i :=(le_add_of_nonneg_right (Real.log_nonneg hm)).trans_eq (inc n i).symm
  obtain ⟨a,ha,ha1,hfloor⟩ := RealUniformSurprise.row_floor p d hmin hd (log m) pad
  let G := 1-log a
  have hG : 0<G := by dsimp [G];linarith [Real.log_nonpos ha.le ha1]
  have hκ : 0<δ^2/(2*G^2) := by positivity
  refine ⟨δ^2/(2*G^2),hκ,?_⟩
  intro N hN W Nlast hsource
  obtain ⟨par,href,_⟩ := RealStopTree.ordinary d time ord N hN pad
  change ∀ n x,par n (W (n+1) x)=W n x at href
  have hW (n) : Measurable (W n) := measurable_read _ _ _ _ _
  let e := prob μ W par
  let loc := fun n (i:Words A (N n))=>shift L b (N n) pad i
  let lab := fun c (n:ℕ) (i:Live μ W n) (j:Live μ W (n+1))=>
    observe E (m^(n+1) • Q c (loc (n+1) j.val-loc n i.val))
  have ht (n) (i:Live μ W n) : ∑ j,e n i j=1 := normalized μ W hW par href n i
  have hk (n) (i:Live μ W n) (j:Live μ W (n+1)) : 0≤e n i j := by
    unfold e prob
    split
    · exact div_nonneg j.2.le i.2.le
    · rfl
  have hqR (c) : ‖Q c‖*R≤KP*R := mul_le_mul_of_nonneg_right (hQ c) hR
  have hB : 0<(B:ℝ) := by dsimp [B];positivity
  obtain ⟨bad,hbad,H⟩ := RealEntropyRestricted.restricted μ W hW par href lab Nlast hδ.le hG hB
    (fun c n hn i=>by
      have hh := ActualBlockEntropy.actual p L b code hE rec d hL m hm0 N hN pad R hr (Q c) E K C
        ((add_le_add (hqR c) le_rfl).trans hc) ((mul_le_mul_of_nonneg_left (hqR c) (by linarith)).trans he) par href n i
      exact (le_sub_iff_add_le.mpr (hsource c n hn i)).trans hh)
    (fun c n _ i j hj=>by
      have hh := RealUniformSurprise.label_deviation (e n i) (hk n i) (ht n i) (lab c n i) ha ha1
        (hfloor time (fun n i=>(inc n i).le) N hN par href n i) j hj
      exact hh.trans (by dsimp [G];linarith))
  refine ⟨bad,hbad,?_⟩
  intro c P hP hnet y
  let win := fun (n:ℕ) (i:Live μ W n)=>window E (m^(n+1) • (y-P (loc n i.val))) Wsize
  apply H c win (fun n _ i=>by dsimp [win,B];exact_mod_cast window_card E _ Wsize)
  intro x i hix hit
  apply RealAddressFlags.flags μ W hW par href _ Nlast x _ i hix
  intro n hn a j ha' hj
  change decide (lab c n a j∈win n a)=true
  apply decide_eq_true
  have hh := TrueBallWindows.actual L b code rec d hL m hm N hN pad R hr P (Q c) hnet D Wsize E Nlast
    (le_trans (by linarith only [mul_le_mul_of_nonneg_right hP hR]) hw) y x hit n hn
  change observe E ((m^(n+1)) • Q c (loc (n+1) (W (n+1) x)-loc n (W n x)))∈
    window E ((m^(n+1)) • (y-P (loc n (W n x)))) Wsize at hh
  rwa [ha',hj] at hh
#print axioms geometric
end ConditionalPowers.OriginalGridCap
