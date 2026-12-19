import MultiplicativeConvolutions.EntropyGridGrowth
import MultiplicativeConvolutions.ContinuousCorrectedFekete
import MultiplicativeConvolutions.RealClockMarkovAverages

/-! Haar stationary entropy of the actual original process. Positive
linear depth rate exists on all real depths, with the exact original
clock and original path posterior used in its definition. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarStationaryEntropyRate

open Filter MeasureTheory Topology ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.RealClockMarkovAverages
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.EntropyGridGrowth
open MultiplicativeConvolutions.ContinuousCorrectedFekete
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ)
  (p : ∀ i,Fin (m i)→ℝ) (H : Measure (clockGroup s))

omit [Fintype I] in
theorem measurable_physical_embed : Measurable (embedState : ClockGroup I→State I) := by
  apply measurable_pi_lambda
  intro i
  have hi : Measurable (fun v : ClockGroup I=>v i) := measurable_pi_apply i
  have h1 := measurable_fst.comp hi
  have h2 := (measurable_of_countable signValue).comp (measurable_snd.comp hi)
  exact h1.prodMk (h2.mul (Real.measurable_exp.comp h1.neg))

omit [Fintype I] in
theorem embedded_validSlope (v : ClockGroup I) : validSlope (embedState v) := by
  intro i
  change |signValue (v i).2*Real.exp (-(v i).1)|=_
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  unfold signValue
  split <;> simp [embedState]

def entropyAt (t : ℝ) (v : clockGroup s) : ℝ :=
  averageEntropy P C B μ g t (embedState v.val)

def steadyEntropy (t : ℝ) : ℝ := ∫ v,entropyAt P C B μ g s t v ∂normalized s p H

theorem measurable_entropyAt (t : ℝ) : Measurable (entropyAt P C B μ g s t) :=
  (measurable_averageEntropy P C B μ g t).comp (measurable_physical_embed.comp measurable_subtype_coe)

theorem entropyAt_band (t : ℝ) (v : clockGroup s) :
    0≤entropyAt P C B μ g s t v ∧ entropyAt P C B μ g s t v≤logGridSize J B t :=
  ⟨average_nonnegative P C B μ g t _,average_le_log P C B μ g t _⟩

theorem entropyAt_integrable [IsFiniteMeasure (normalized s p H)] (t : ℝ) :
    Integrable (entropyAt P C B μ g s t) (normalized s p H) :=
  (integrable_const (logGridSize J B t)).mono' (measurable_entropyAt P C B μ g s t).aestronglyMeasurable
    (Eventually.of_forall fun v=>by
      rw [Real.norm_of_nonneg (entropyAt_band P C B μ g s t v).1]
      exact (entropyAt_band P C B μ g s t v).2)

theorem steadyEntropy_band [IsProbabilityMeasure (normalized s p H)] (t : ℝ) :
    0≤steadyEntropy P C B μ g s p H t ∧ steadyEntropy P C B μ g s p H t≤logGridSize J B t := by
  unfold steadyEntropy
  constructor
  · exact integral_nonneg fun v=>(entropyAt_band P C B μ g s t v).1
  · refine (integral_mono (entropyAt_integrable P C B μ g s p H t) (integrable_const _) fun v=>
      (entropyAt_band P C B μ g s t v).2).trans_eq ?_
    simp

attribute [local irreducible] normalized averageEntropy entropyAt steadyEntropy blockCost logGridSize

theorem integral_quasi_add {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q]
    (f T F : Z→ℝ) (C₀ : ℝ) (hf : Integrable f Q) (hT : Integrable T Q) (hF : Integrable F Q)
    (h : ∀ᵐ x ∂Q,f x+T x-C₀≤F x) :
    (∫ x,f x ∂Q)+(∫ x,T x ∂Q)-C₀≤∫ x,F x ∂Q := by
  let U : Z→ℝ := fun x=>f x+T x
  have hU : Integrable U Q := hf.add hT
  have k : (∫ x,U x-C₀ ∂Q)≤∫ x,F x ∂Q :=
    integral_mono_ae (hU.sub (integrable_const C₀)) hF h
  have hK : (∫ x,U x-C₀ ∂Q)=(∫ x,U x ∂Q)-(∫ _ : Z,C₀ ∂Q) :=
    integral_sub hU (integrable_const C₀)
  have hSum : (∫ x,U x ∂Q)=(∫ x,f x ∂Q)+(∫ x,T x ∂Q) := integral_add hf hT
  rw [hK,hSum,integral_const] at k
  simpa only [probReal_univ,one_smul] using k

variable [∀ i,NeZero (m i)] [H.IsAddHaarMeasure]
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) (hs₀ : ∀ i j,0 < |s i j|)
    {δ : ℝ} (hδ : 0<δ) (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1) (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    (W : ℝ) (hW : ∀ i j,clockDuration (s i) j≤W)
    (hB : ∀ j,diameterBudget P C j≤B)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)

set_option maxHeartbeats 2200000 in
include hde hs hs₀ hδ hD hE hp hp1 hμ hW hB hMaps in
theorem steadyEntropy_superadditive (t u : ℝ) (ht : 0≤t) (hu : 0≤u) :
    steadyEntropy P C B μ g s p H (t+u)≥
      steadyEntropy P C B μ g s p H t+steadyEntropy P C B μ g s p H u-blockCost J B := by
  let M := normalized s p H
  haveI : IsProbabilityMeasure M := normalized_probability s p hp hp1 hδ hD hW H
  let f : clockGroup s→ℝ := entropyAt P C B μ g s u
  let T : clockGroup s→ℝ := expectReal s hδ hD μ t f
  have hF : Measurable f := measurable_entropyAt P C B μ g s u
  have h0 (z : clockGroup s) : 0≤f z := (entropyAt_band P C B μ g s u z).1
  have hU (z : clockGroup s) : f z≤logGridSize J B u := (entropyAt_band P C B μ g s u z).2
  have hM0 : 0≤logGridSize J B u := by unfold logGridSize; exact Real.log_natCast_nonneg _
  have hTM : Measurable T :=
    (measurable_expectReal s hδ hD μ hs₀ f hF h0).comp
      ((measurable_const : Measurable (fun _ : clockGroup s=>t)).prodMk measurable_id)
  have hTB (v : clockGroup s) : ‖T v‖≤logGridSize J B u := by
    have hBnd : 0≤T v ∧ T v≤logGridSize J B u :=
      expectReal_in_band s hδ hD μ hs₀ t f v hF h0 hM0 hU
    rw [Real.norm_of_nonneg hBnd.1]
    exact hBnd.2
  have hTI : Integrable T M := Integrable.of_bound hTM.aestronglyMeasurable _ (Eventually.of_forall hTB)
  have hTEq (v : clockGroup s) : T v =
      ∫ x,averageEntropy P C B μ g u (advance s hδ hD t (embedState v.val) x)
        ∂Measure.pi (fun i=>MultiplicativeConvolutions.BernoulliPrefixLaw.law (μ i)) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    unfold f entropyAt
    change averageEntropy P C B μ g u (embedState (groupAdvance s hδ hD t v x).val)=_
    rw [embed_groupAdvance s hs₀ hδ hD]
  have hS : ∀ᵐ v ∂M,entropyAt P C B μ g s t v+T v-blockCost J B≤entropyAt P C B μ g s (t+u) v := by
    filter_upwards [normalized_carried_by_stateSpace s p (fun _=>W) hW H] with v hv
    rw [hTEq]
    unfold entropyAt
    exact averaged_original_clock_superadditivity P C B μ g s e σ hde hs hδ hD hE hB b hMaps
      hs₀ t u ht hu (embedState v.val) (embedded_validSlope v.val)
      (fun i=>(stateSpace_delays s (fun _=>W) v hv i).1)
  have h := integral_quasi_add M (entropyAt P C B μ g s t) T (entropyAt P C B μ g s (t+u))
    (blockCost J B) (entropyAt_integrable P C B μ g s p H t) hTI
    (entropyAt_integrable P C B μ g s p H (t+u)) hS
  have hStat : (∫ v,T v ∂M)=steadyEntropy P C B μ g s p H u := by
    unfold steadyEntropy
    exact expectReal_stationary s hδ hD μ hs₀ p hp hp1 hμ t ht H f hF h0 (logGridSize J B u) hU
  rw [hStat] at h
  simpa only [steadyEntropy] using h

set_option maxHeartbeats 2200000 in
include hde hs hs₀ hδ hD hE hp hp1 hμ hW hB hMaps in
theorem original_haar_entropy_rate :
    let G := steadyEntropy P C B μ g s p H
    ∃ D : ℝ, Tendsto (fun t : ℝ=>G t/t) atTop (𝓝 D) ∧
      (∀ n : ℕ,0<n→(G n-blockCost J B)/(n:ℝ)≤D) ∧
      ∀ d : ℝ,d<D→∃ n : ℕ,0<n ∧ d<(G n-blockCost J B)/(n:ℝ) := by
  intro G
  haveI : IsProbabilityMeasure (normalized s p H) := normalized_probability s p hp hp1 hδ hD hW H
  have hc : 0≤blockCost J B := by
    unfold blockCost
    exact add_nonneg (Real.log_natCast_nonneg _) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
  have hS (t u : ℝ) (ht : 0≤t) (hu : 0≤u) : G t+G u-blockCost J B≤G (t+u) :=
    steadyEntropy_superadditive P C B μ g s p H e σ hde hs hs₀ hδ hD hE hp hp1 hμ W hW hB b hMaps t u ht hu
  let U := (Fintype.card J:ℝ)*(1+Real.log (4*(B:ℝ)+3))
  have hB' (n : ℕ) (hn : 0<n) : G n≤U*n+blockCost J B := by
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    have hb : 0≤Real.log (4*(B:ℝ)+3) := Real.log_nonneg (by nlinarith [show 0≤(B:ℝ) by positivity])
    have h := (steadyEntropy_band P C B μ g s p H (n:ℝ)).2.trans (log_grid_growth J B (by positivity))
    have Hmul := mul_le_mul_of_nonneg_right (show 1≤(n:ℝ) from hn') hb
    dsimp [U]
    nlinarith only [h,hc,mul_le_mul_of_nonneg_left Hmul (show 0≤(Fintype.card J:ℝ) by positivity)]
  obtain ⟨D,hD',hB₁,hB₂⟩ := corrected_entropy_rate_positive (fun n=>G n) (blockCost J B) U hc
    (fun m n=>by simpa only [Nat.cast_add] using hS m n (by positivity) (by positivity)) hB'
  exact ⟨D,real_rate_from_integer_limits G (blockCost J B) D
    (fun t _=>(steadyEntropy_band P C B μ g s p H t).1) hS hD',hB₁,hB₂⟩

end MultiplicativeConvolutions.HaarStationaryEntropyRate
