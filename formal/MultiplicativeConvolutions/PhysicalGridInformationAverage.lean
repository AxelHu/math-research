import MultiplicativeConvolutions.HaarExactCalendarInformation
import MultiplicativeConvolutions.RealGridAgreesDyadic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The Haar mean of the original finite stopped information is
dominated by and converges on dyadic depths to the genuine exact
information of that same original clock. -/
noncomputable section
namespace MultiplicativeConvolutions.PhysicalGridInformationAverage

open Filter MeasureTheory Topology Set ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockObservableMeans
open MultiplicativeConvolutions.ActualCalendarInformationComparison
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open MultiplicativeConvolutions.HaarExactCalendarInformation
open MultiplicativeConvolutions.RealGridAgreesDyadic
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

def physicalGridInfo (t r : ℝ) (q : State I×Flat V) : ℝ :=
  if physicalDelays q.1 ∧ boundedSlope q.1 then realCalInfo P C B μ g e hδ hE t r q.1 q.2 else 0

theorem measurable_physicalGridInfo (t r : ℝ) :
    Measurable (physicalGridInfo P C B μ g e hδ hE t r) :=
  Measurable.ite (measurable_fst (measurableSet_physicalDelays.inter measurableSet_boundedSlope))
    (measurable_realCalInfo P C B μ g e hδ hE t r) measurable_const

theorem physicalGridInfo_le_exact (t r : ℝ) (q : State I×Flat V) :
    0≤physicalGridInfo P C B μ g e hδ hE t r q ∧
      physicalGridInfo P C B μ g e hδ hE t r q≤physicalExactInfo P C μ g e hδ hE t q := by
  by_cases hq : physicalDelays q.1 ∧ boundedSlope q.1
  · rw [physicalGridInfo,if_pos hq,physicalExactInfo_eq P C μ g e hδ hE t q hq.1 hq.2]
    exact realCalInfo_nonneg_le_exact P C B μ g e hδ hE t r q.1 q.2
  · rw [physicalGridInfo,if_neg hq]
    exact ⟨le_rfl,(physicalExactInfo_band P C μ g e hδ hE t q).1⟩

theorem physicalGridInfo_band (t r : ℝ) (q : State I×Flat V) :
    0≤physicalGridInfo P C B μ g e hδ hE t r q ∧
      physicalGridInfo P C B μ g e hδ hE t r q≤wordBudget m δ t :=
  ⟨(physicalGridInfo_le_exact P C B μ g e hδ hE t r q).1,
    (physicalGridInfo_le_exact P C B μ g e hδ hE t r q).2.trans
      (physicalExactInfo_band P C μ g e hδ hE t q).2⟩

theorem physicalGridInfo_binary_tendsto (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ) (q : State I×Flat V) :
    Tendsto (fun n : ℕ=>physicalGridInfo P C B μ g e hδ hE t ((n:ℝ)*Real.log 2) q) atTop
      (𝓝 (physicalExactInfo P C μ g e hδ hE t q)) := by
  by_cases hD : physicalDelays q.1
  · by_cases hS : boundedSlope q.1
    · simpa only [physicalGridInfo,if_pos (And.intro hD hS),
        physicalExactInfo_eq P C μ g e hδ hE t q hD hS] using
        realCalInfo_binary_tendsto P C B μ g e hδ hE hB t q.1 q.2 hS
    · simp only [physicalGridInfo,if_neg (fun h : _∧_=>hS h.2),physicalExactInfo,if_pos hD,
        safeCalExactInfo,if_neg hS,tendsto_const_nhds]
  · simp only [physicalGridInfo,if_neg (fun h : _∧_=>hD h.1),physicalExactInfo,if_neg hD,tendsto_const_nhds]

variable (s : ∀ i,Fin (m i)→ℝ) (p : ∀ i,Fin (m i)→ℝ) (H : Measure (clockGroup s))

def gridInformationAt (t r : ℝ) (q : clockGroup s) : ℝ :=
  meanObs μ g (physicalGridInfo P C B μ g e hδ hE t r) (embedState q.val)

def steadyGridInformation (t r : ℝ) : ℝ :=
  ∫ q,gridInformationAt P C B μ g e hδ hE s t r q ∂normalized s p H

variable [IsProbabilityMeasure (normalized s p H)]

theorem gridInformationAt_measurable (t r : ℝ) :
    Measurable (gridInformationAt P C B μ g e hδ hE s t r) :=
  (measurable_meanObs μ g _ (measurable_physicalGridInfo P C B μ g e hδ hE t r)).comp
    (measurable_physical_embed.comp measurable_subtype_coe)

theorem gridInformationAt_band (t r : ℝ) (q : clockGroup s) :
    0≤gridInformationAt P C B μ g e hδ hE s t r q ∧
      gridInformationAt P C B μ g e hδ hE s t r q≤wordBudget m δ t :=
  meanObs_band μ g _ (measurable_physicalGridInfo P C B μ g e hδ hE t r) _
    (fun z=>(physicalGridInfo_band P C B μ g e hδ hE t r z).1)
    (fun z=>(physicalGridInfo_band P C B μ g e hδ hE t r z).2) (embedState q.val)

theorem steadyGridInformation_le_exact (hB : ∀ j,diameterBudget P C j≤B) (t r : ℝ) :
    steadyGridInformation P C B μ g e hδ hE s p H t r≤
      steadyExactInformation P C μ g e hδ hE s p H t := by
  let F := physicalGridInfo P C B μ g e hδ hE t r
  let G := physicalExactInfo P C μ g e hδ hE t
  let K := wordBudget m δ t
  let M := normalized s p H
  have hBd (z : State I×Flat V) :
      0≤F z ∧ F z≤K ∧ 0≤G z ∧ G z≤K :=
    ⟨(physicalGridInfo_band P C B μ g e hδ hE t r z).1,
      (physicalGridInfo_band P C B μ g e hδ hE t r z).2,
      (physicalExactInfo_band P C μ g e hδ hE t z).1,
      (physicalExactInfo_band P C μ g e hδ hE t z).2⟩
  have hf : Measurable F := measurable_physicalGridInfo P C B μ g e hδ hE t r
  have hg : Measurable G := measurable_physicalExactInfo P C μ g e hδ hE B hB t
  have hPoint (v : State I) : meanObs μ g F v≤meanObs μ g G v := by
    have hfi : Integrable (fun c=>F (v,c)) (calLaw μ g) :=
      Integrable.of_bound (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable K
        (Eventually.of_forall fun c=>by rw [Real.norm_of_nonneg (hBd _).1]; exact (hBd _).2.1)
    have hgi : Integrable (fun c=>G (v,c)) (calLaw μ g) :=
      Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable K
        (Eventually.of_forall fun c=>by rw [Real.norm_of_nonneg (hBd _).2.2.1]; exact (hBd _).2.2.2)
    exact integral_mono hfi hgi (fun c=>(physicalGridInfo_le_exact P C B μ g e hδ hE t r (v,c)).2)
  have hI (f : State I×Flat V→ℝ) (hh : Measurable f) (h₀ : ∀ z,0≤f z) (hU : ∀ z,f z≤K) :
      Integrable (fun v : clockGroup s=>meanObs μ g f (embedState v.val)) M := by
    have hm : Measurable (fun v : clockGroup s=>meanObs μ g f (embedState v.val)) := (measurable_meanObs μ g f hh).comp (measurable_physical_embed.comp measurable_subtype_coe)
    refine Integrable.of_bound hm.aestronglyMeasurable K (Eventually.of_forall fun v=>?_ )
    have h := meanObs_band μ g f hh K h₀ hU (embedState v.val)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  exact integral_mono (hI F hf (fun z=>(hBd z).1) (fun z=>(hBd z).2.1))
    (hI G hg (fun z=>(hBd z).2.2.1) (fun z=>(hBd z).2.2.2)) (fun v=>hPoint (embedState v.val))

theorem steadyGridInformation_binary_tendsto (hB : ∀ j,diameterBudget P C j≤B) (t : ℝ) :
    Tendsto (fun n : ℕ=>steadyGridInformation P C B μ g e hδ hE s p H t ((n:ℝ)*Real.log 2)) atTop
      (𝓝 (steadyExactInformation P C μ g e hδ hE s p H t)) := by
  unfold steadyGridInformation steadyExactInformation
  apply tendsto_integral_of_dominated_convergence (fun _=>wordBudget m δ t)
  · intro n
    exact (gridInformationAt_measurable P C B μ g e hδ hE s t (n*Real.log 2)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun v=>by
      have h := gridInformationAt_band P C B μ g e hδ hE s t (n*Real.log 2) v
      rw [Real.norm_of_nonneg h.1]
      exact h.2
  · apply Eventually.of_forall
    intro v
    change Tendsto (fun n : ℕ=>meanObs μ g (physicalGridInfo P C B μ g e hδ hE t (n*Real.log 2))
      (embedState v.val)) atTop (𝓝 (meanObs μ g (physicalExactInfo P C μ g e hδ hE t) (embedState v.val)))
    unfold meanObs
    apply tendsto_integral_of_dominated_convergence (fun _=>wordBudget m δ t)
    · intro n
      exact ((measurable_physicalGridInfo P C B μ g e hδ hE t (n*Real.log 2)).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall fun c=>by
        have h := physicalGridInfo_band P C B μ g e hδ hE t (n*Real.log 2) (embedState v.val,c)
        rw [Real.norm_of_nonneg h.1]
        exact h.2
    · exact Eventually.of_forall fun c=>physicalGridInfo_binary_tendsto P C B μ g e hδ hE hB t (embedState v.val,c)

end MultiplicativeConvolutions.PhysicalGridInformationAverage
