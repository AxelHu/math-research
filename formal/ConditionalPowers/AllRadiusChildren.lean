import ConditionalPowers.ScaledBallCover
import ConditionalPowers.CylinderBallRounding
import ConditionalPowers.DelayedChildGeometry
import ConditionalPowers.CompactSourceCap
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 600000
open MeasureTheory Set Metric Finset Real
open scoped Classical
namespace ConditionalPowers.AllRadiusChildren
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct RealStopGeometry
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {A T : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

/-- A common unrestricted tail cap implies whole terminal child caps
after *any* bounded overshoot on each arm. Conditioning on the past
uses the fresh product law; the one deletion is independent of every
choice of the target, linear map, and continuations. -/
theorem simultaneous (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hb:∀ z,‖eval code z‖≤R)
    (B KP s γ Cdel Cball :ℝ) (T₀:ℝ) (r:I→ℝ) (hr:∀ i,r i≤B)
    (N:I→ℕ) (hN:∀ i x,T₀-r i≤elapsed (d i) x (N i))
    (D:Set ((∀ i,T i)→L[ℝ](J→ℝ))) (hD:∀ P∈D,‖P‖≤KP) :
    let μ:=addressLaw p
    let M:=exp T₀
    let ε:=exp B*R*exp (-T₀)
    let W:=read d (fun i=>T₀-r i) N hN pad
    let b₀:=shift L b N pad
    (∃ τ : Measure (∀ i,T i),IsFiniteMeasure τ ∧ τ≤μ.map (eval code) ∧ 1-τ.real univ≤Cdel*M^(-γ) ∧
      ∀ P∈D,∀ y:J→ℝ,(τ.map P).real (closedBall y (1/M))≤Cball*M^(-s)) →
    ∃ bad : Finset (Words A N), μ.real (W ⁻¹' (bad:Set _))≤(2*Cdel)*exp (-γ*T₀) ∧
      ∀ ρ:ℝ,∀ P∈D,∀ (y:J→ℝ) (hit:Finset (Words A N)),
        (∀ w∈hit,w∉bad ∧ ∃ v:∀ i,T i,‖v-b₀ w‖≤ε ∧ ‖P v-y‖≤ρ*exp (-T₀)) →
        μ.real (W ⁻¹' (hit:Set _))≤(2*(ScaledBallCover.count (Y:=J→ℝ) (ρ+2*KP*(exp B*R)):ℝ)*Cball)*exp (-s*T₀) := by
  classical
  intro μ M ε W b₀ ht
  obtain ⟨τ,inst,hdom,hdel,hcap⟩:=ht
  letI := inst
  have hf : Measurable (eval code) := measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  obtain ⟨bad,hbad,H⟩ := CylinderBallRounding.balls (Y:=J→ℝ) μ (eval code) hf τ hdom W
    (measurable_read _ _ _ _ _) b₀ ε (DelayedChildGeometry.distance L b code rec d hL T₀ B r hr N hN pad R hR hb)
  have hpow (a:ℝ) : M^(-a)=exp (-a*T₀) := by rw [rpow_def_of_pos (exp_pos _),log_exp,mul_comm]
  refine ⟨bad,(hbad.trans (mul_le_mul_of_nonneg_left hdel (by norm_num))).trans_eq (by rw [hpow,mul_assoc]),?_⟩
  intro ρ P hp y hit hhit
  have htgt : ρ*exp (-T₀)+2*‖P‖*ε≤(ρ+2*KP*(exp B*R))/M := by
    have hr' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD P hp) (by norm_num : (0:ℝ)≤2))
      (show 0≤exp B*R*exp (-T₀) by positivity)
    dsimp only [ε,M]
    rw [div_eq_mul_inv,←Real.exp_neg]
    calc
      _ ≤ ρ*exp (-T₀)+2*KP*(exp B*R*exp (-T₀)) := add_le_add le_rfl hr'
      _ = _ := by ring
  refine (H P y _ hit hhit).trans ?_
  let A₀:=ρ+2*KP*(exp B*R)
  have hunit (q:J→ℝ) : (τ.map P).real (closedBall q M⁻¹)≤Cball*M^(-s) := by simpa only [one_div] using hcap P hp q
  have hh:=ScaledBallCover.count_bound A₀ (τ.map P) (inv_pos.mpr (exp_pos T₀)) hunit y
  have hmain: (τ.map P).real (closedBall y (ρ*exp (-T₀)+2*‖P‖*ε))≤(ScaledBallCover.count (Y:=J→ℝ) A₀:ℝ)*(Cball*M^(-s)) :=
    (measureReal_mono (closedBall_subset_closedBall (htgt.trans_eq (div_eq_mul_inv ..)))).trans hh
  exact (mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ)≤2)).trans_eq (by rw [hpow];dsimp only [A₀];ring)
#print axioms simultaneous
end ConditionalPowers.AllRadiusChildren
