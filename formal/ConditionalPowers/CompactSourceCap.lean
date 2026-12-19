import ConditionalPowers.OriginalCommonTail
import ConditionalPowers.SourceExponentChoice
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Set Metric Finset Real
open scoped Classical
namespace ConditionalPowers.CompactSourceCap
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  EntropyLower EntropyObservations EntropyFromLabels BlockGridGeometry LabelNetGeometry

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {A T : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

/-- The no-past, arbitrary-continuation form of the simultaneous source
cap, conditional only on the cited uniform positive excess of the source
grid entropy in its real incoming frames. A common submeasure of the
uncut coded product is obtained BEFORE any map or target is chosen. -/
theorem from_uniform_entropy (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin : ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (D : Set ((∀ i,T i)→L[ℝ](J→ℝ))) (hD : IsCompact D) (s t A₀ l₀ radius : ℝ)
    (hs : 0≤s) (hst : s<t) :
    let μ := addressLaw p
    let ξ := μ.map (eval code)
    (∀ l:ℝ,0<l → l₀≤l →
      let m := exp l
      let N := fun (n:ℕ) (_:I)=>⌈log (m^n)/bmin⌉₊
      let W := fun n=>read d (fun _=>log (m^n)) (N n) (PhysicalSimilarityCriterion.horizon hmin d hd _) pad
      ∃ K : ℕ, ∀ Q∈D,∀ n (i:Live μ W n),
        let v := fun x : Addr A=>m • Q (frame L (m^n) (N n) pad i.val (eval code x))
        t*l-A₀≤entropy μ (observe K ∘ v)) →
    ∃ γ : ℝ,0<γ ∧ ∃ Cdel Cball : ℝ,0≤Cdel ∧ 0≤Cball ∧ ∀ M:ℝ,1≤M →
      ∃ τ : Measure (∀ i,T i),IsFiniteMeasure τ ∧ τ≤ξ ∧ 1-τ.real univ≤Cdel*M^(-γ) ∧
        ∀ P∈D,∀ y:J→ℝ,(τ.map P).real (closedBall y (radius/M))≤Cball*M^(-s) := by
  classical
  intro μ ξ hEntropy
  obtain ⟨KP,hKP,hDnorm⟩ := hD.isBounded.exists_pos_norm_le
  let C := ⌈KP*R+1⌉₊
  let Wsize := ⌈2*R+KP*R+radius⌉₊
  let B := ((2*Wsize+1)^Fintype.card J:ℕ)
  let Z := (Fintype.card J:ℝ)*log (2*C+1)
  obtain ⟨l,hl,hl₀,u,hGain,hRate,hPay⟩ := SourceExponentChoice.choose_time s t A₀ Z (log B) l₀ hs hst
  let m := exp l
  have hm : 1<m := one_lt_exp_iff.mpr hl
  have hlog : log m=l := log_exp _
  obtain ⟨S,hSD,hnet⟩ := SourceExponentChoice.net D hD m⁻¹ (inv_pos.mpr (exp_pos l))
  let Q := fun i:S=>i.val
  let E := ⌈(m+1)*(KP*R)⌉₊
  obtain ⟨K,hK⟩ := hEntropy l hl hl₀
  have hQ (i:S) : ‖Q i‖≤KP := hDnorm _ (hSD _ i.2)
  obtain ⟨γ,hγ,Cdel,hCdel,H⟩ := OriginalCommonTail.common_tail p L b code hE rec d hL hmin hd m hm pad R hR hr Q KP hQ u 1 radius zero_lt_one E K C Wsize
    (Nat.le_ceil _) (Nat.le_ceil _) (Nat.le_ceil _) hGain (fun c n i=>hPay.trans (hK (Q c) (hSD c c.2) n i))
  refine ⟨γ,hγ,Cdel,exp (u-log B),hCdel,(exp_pos _).le,?_⟩
  intro M hM
  obtain ⟨τ,hτ,hdom,hdel,hcap⟩ := H M hM
  refine ⟨τ,hτ,hdom,hdel,?_⟩
  intro P hp y
  obtain ⟨q,hq,hclose⟩ := hnet P hp
  refine (hcap ⟨q,hq⟩ P (hDnorm P hp) hclose y).trans ?_
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply Real.rpow_le_rpow_of_exponent_le hM
  rw [hlog,neg_div]
  exact neg_le_neg hRate
#print axioms from_uniform_entropy
end ConditionalPowers.CompactSourceCap
