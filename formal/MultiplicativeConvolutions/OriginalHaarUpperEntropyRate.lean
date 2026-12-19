import MultiplicativeConvolutions.HaarOriginalInformationGap
import MultiplicativeConvolutions.DyadicLatticeEntropyUpper

/-! The upper entropy increment of the paper's original Haar
stationary rates lemma. The dyadic limit is needed only on the
natural dyadic time lattice; arbitrary grids use data processing. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalHaarUpperEntropyRate

open Set Filter MeasureTheory ProbabilityTheory Topology
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.HaarExactCalendarInformation
open MultiplicativeConvolutions.PhysicalGridInformationAverage
open MultiplicativeConvolutions.HaarOriginalInformationGap
open MultiplicativeConvolutions.DyadicLatticeEntropyUpper
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
  (hs : ∀ i j,s i j=σ i (g i j)) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hs₀ : ∀ i j,0 < |s i j|)
  (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
  (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
  (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
  {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)
  (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)

set_option maxHeartbeats 1600000 in
include hB hδ hE hde hs hD hs₀ hp hp1 hμ hL hMaps in
theorem original_haar_upper_entropy_increment (D : ℝ)
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P C B μ g s p H r/r) atTop (𝓝 D)) :
    ∀ t u,0≤t→0≤u→steadyEntropy P C B μ g s p H (t+u)-steadyEntropy P C B μ g s p H t
      ≤u*D+Real.log (5^(Fintype.card J):ℕ) := by
  haveI : IsProbabilityMeasure (normalized s p H) :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hL H
  let A := steadyEntropy P C B μ g s p H
  let Inf := steadyExactInformation P C μ g e hδ hE s p H
  let F := steadyGridInformation P C B μ g e hδ hE s p H
  let K := Real.log (5^(Fintype.card J):ℕ)
  let d := Real.log 2
  have hd : 0<d := Real.log_pos (by norm_num)
  have hGap (t u : ℝ) (ht : 0≤t) : |A (t+u)-A u-F t (t+u)|≤K :=
    steadyEntropy_information_grid_gap P C B hB μ g e σ hδ hE s hde hs hD hs₀ p
      (fun i j=>(hp i j).le) hp1 hμ H hL b hMaps t u ht
  apply dyadic_entropy_upper_increment A Inf K D d hd hRate
  · exact steadyExactInformation_add P C μ g e hδ hE s p H σ hde hs hD hs₀ hp hp1 hμ hL B hB b hMaps
  · intro u _
    exact steadyExactInformation_nonneg P C μ g e hδ hE s p H B hB u
  · intro n ε hε
    let u := (n:ℝ)*d
    have hu : 0≤u := mul_nonneg (by positivity) hd.le
    have hLmt := steadyGridInformation_binary_tendsto P C B μ g e hδ hE s p H hB u
    have hSeq : Tendsto (fun m : ℤ=>m.toNat+n) atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [eventually_ge_atTop (k:ℤ)] with m hm
      have hm₀ : 0≤m := (Int.natCast_nonneg k).trans hm
      have h' : (k:ℤ)≤(m.toNat:ℤ) := by rwa [Int.toNat_of_nonneg hm₀]
      have hk : k≤m.toNat := by exact_mod_cast h'
      exact hk.trans (Nat.le_add_right _ _)
    have hLimit : Tendsto (fun m : ℤ=>F u ((m.toNat+n:ℕ)*d)) atTop (𝓝 (Inf u)) := hLmt.comp hSeq
    have hNear := (tendsto_order.1 hLimit).1 (Inf u-ε) (by linarith)
    filter_upwards [hNear,eventually_ge_atTop (0:ℤ)] with m hm hm₀
    have hR : (0:ℝ)≤m := by exact_mod_cast hm₀
    have hT : (0:ℝ)≤(m:ℝ)*d := mul_nonneg hR hd.le
    have he : ((m.toNat+n:ℕ):ℝ)*d=u+(m:ℝ)*d := by
      rw [Nat.cast_add,←Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg hm₀]
      unfold u
      ring
    change Inf u-ε<F u (((m.toNat+n:ℕ):ℝ)*d) at hm
    rw [he] at hm
    have hh := (abs_le.mp (hGap u ((m:ℝ)*d) hu)).1
    change Inf u-K-ε≤A ((m+n:ℤ)*d)-A ((m:ℝ)*d)
    have he' : ((m+n:ℤ):ℝ)*d=u+(m:ℝ)*d := by push_cast; unfold u; ring
    rw [he']
    linarith only [hm,hh]
  · intro t u ht hu
    have hh := (abs_le.mp (hGap u t hu)).2
    have hF := steadyGridInformation_le_exact P C B μ g e hδ hE s p H hB u (u+t)
    change F u (u+t)≤Inf u at hF
    rw [add_comm t u]
    linarith only [hh,hF]

end MultiplicativeConvolutions.OriginalHaarUpperEntropyRate
