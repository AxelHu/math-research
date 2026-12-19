import ConditionalPowers.OriginalGridCap
import ConditionalPowers.GridResidualTime
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Set Metric Finset Real
open scoped Classical
namespace ConditionalPowers.OriginalCommonTail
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
theorem common_tail (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin : ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a)
    (m : ℝ) (hm : 1<m) (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (Q : F→(∀ i,T i)→L[ℝ](J→ℝ)) (KP : ℝ) (hQ : ∀ c,‖Q c‖≤KP) (u δ D : ℝ) (hδ : 0<δ)
    (E K C Wsize : ℕ) (hc : KP*R+1≤(C:ℝ)) (he : (m+1)*(KP*R)≤(E:ℝ)) (hw : 2*R+KP*R+D≤(Wsize:ℝ)) :
    let μ := addressLaw p
    let B := ((2*Wsize+1)^Fintype.card J:ℕ)
    let N := fun (n:ℕ) (_:I)=>⌈log (m^n)/bmin⌉₊
    let hN (n:ℕ) := PhysicalSimilarityCriterion.horizon hmin d hd (log (m^n))
    let W := fun n=>read d (fun _=>log (m^n)) (N n) (hN n) pad
    let ξ := μ.map (eval code)
    log B<u →
    (∀ c n (i:Live μ W n), let v := fun x : Addr A=>m • Q c (frame L (m^n) (N n) pad i.val (eval code x))
      u+δ+(Fintype.card J:ℝ)*log (2*C+1)≤entropy μ (observe K ∘ v)) →
    ∃ γ : ℝ, 0<γ ∧ ∃ Cdel : ℝ,0≤Cdel ∧ ∀ M:ℝ,1≤M →
      ∃ τ : Measure (∀ i,T i), IsFiniteMeasure τ ∧ τ≤ξ ∧ 1-τ.real univ≤Cdel*M^(-γ) ∧
        ∀ (c:F) (P : (∀ i,T i)→L[ℝ](J→ℝ)) (_ : ‖P‖≤KP) (_ : ‖Q c-P‖≤m⁻¹) (y:J→ℝ),
          (τ.map P).real (closedBall y (D/M))≤exp (u-log B)*M^(-(u-log B)/log m) := by
  classical
  intro μ B N hN W ξ hGain hSrc
  obtain ⟨κ,hκ,hGe⟩ := OriginalGridCap.geometric p L b code hE rec d hL hmin hd m hm.le pad R hR hr Q KP hQ u δ D hδ E K C Wsize hc he hw
  let γ := κ/log m
  have hl := log_pos hm
  have hγ : 0<γ := div_pos hκ hl
  refine ⟨γ,hγ,(Fintype.card F:ℝ)*exp κ,by positivity,?_⟩
  intro M hM
  let a := ⌊log M/log m⌋₊
  have times := GridResidualTime.time m M hm hM
  obtain ⟨bad,hbad,H⟩ := hGe N hN a (fun c n _ i=>hSrc c n i)
  let S := WholePrefixDeletion.event W a bad
  have hS : MeasurableSet S := WholePrefixDeletion.event_meas μ W (fun _=>measurable_read _ _ _ _ _) a bad
  let T₀ := (μ.restrict Sᶜ).map (eval code)
  have hcode : Measurable (eval code) := measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  obtain ⟨hle,hgap,hpush⟩ := GridResidualTime.push (Y:=J→ℝ) μ (eval code) hcode S hS
  refine ⟨T₀,inferInstance,hle,?_,?_⟩
  · rw [hgap]
    refine hbad.trans ((mul_le_mul_of_nonneg_left (times.2 κ hκ.le) (Nat.cast_nonneg _)).trans_eq ?_)
    dsimp only [γ]
    rw [neg_div,mul_assoc]
  · intro c P hp hd' y
    rw [hpush P P.continuous.measurable y (D/M)]
    have hsub : ((P ∘ eval code) ⁻¹' closedBall y (D/M)) ⊆ {x:Addr A | m^a*‖P (eval code x)-y‖≤D} := by
      intro x hx
      have hh : ‖P (eval code x)-y‖≤D/M := by simpa only [Set.mem_preimage,mem_closedBall,dist_eq_norm,Function.comp_apply] using hx
      have hM0 := zero_lt_one.trans_le hM
      have Hh := (le_div_iff₀ hM0).mp hh
      exact ((mul_le_mul_of_nonneg_right times.1 (norm_nonneg _)).trans_eq (mul_comm _ _)).trans Hh
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((H c P hp hd' y).trans ?_)
    simpa only [neg_mul] using times.2 (u-log B) (sub_nonneg.mpr hGain.le)
#print axioms common_tail
end ConditionalPowers.OriginalCommonTail
