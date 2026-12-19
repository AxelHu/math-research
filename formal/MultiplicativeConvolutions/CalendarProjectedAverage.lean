import MultiplicativeConvolutions.CalendarProjectionLower
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! Restricting the prior calendar to the selected arms has exactly its original law. Consequently the independent-column lower bound holds for full calendar averages with a single depth- and state-independent price. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarProjectedAverage
open Set Filter MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CalendarSubtypeProducts MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.ArmReadoutSplitting MultiplicativeConvolutions.CalendarProjectionLower
open MultiplicativeConvolutions.IdentityFullPrefixEntropy MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
theorem integrate_comparison {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Measure X) (R : Measure Y) [IsProbabilityMeasure Q] (f : X→Y) (hf : MeasurePreserving f Q R)
    (T : Y→ℝ) (U : X→ℝ) (c : ℝ) (hT : Integrable T R) (h₁ : Integrable (fun w=>T (f w)) Q)
    (h₂ : Integrable U Q) (h : ∀ w,T (f w)≤U w+c) : (∫ v,T v ∂R)≤(∫ w,U w ∂Q)+c:=by
  calc
    _ = ∫ w,T (f w) ∂Q:=by
      have hm : AEStronglyMeasurable T (Q.map f):=hf.map_eq ▸ hT.aestronglyMeasurable
      rw [←hf.map_eq,integral_map hf.measurable.aemeasurable hm]
    _ ≤ ∫ w,U w+c ∂Q:=integral_mono h₁ (h₂.add (integrable_const c)) h
    _ = _:=by rw [integral_add h₂ (integrable_const _),integral_const,probReal_univ,one_smul]
theorem fixed_integrable {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsFiniteMeasure Q]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i) (t : ℝ) (s : State I)
    (f : Z→Flat V) (hf : Measurable f) : Integrable (fun x=>calEntropy P C B μ g t s (f x)) Q:=
  integrable_calendar_entropy P C B μ g Q t (fun x=>(s,f x)) (measurable_const.prodMk hf)
set_option maxHeartbeats 180000 in
theorem average_lower (P : J→I→ℝ) (p : I→Prop) (hi : Function.Injective (matrixLinear (matrixPart P p)))
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (B N : ℕ) (hB : ∀ i,(C i).D≤B) (hN : ∀ j,diameterBudget P C j≤N) :
    ∃ c : ℝ,0≤c ∧ ∀ (t : ℝ) (s : State I), (∀ i,|(s i).2|≤1) →
      averageEntropy (idMatrix (Subtype p)) (fun i=>C i.val) B (fun i=>μ i.val) (fun i=>g i.val)
        t (fun i=>s i.val)≤averageEntropy P C N μ g t s+c:=by
  letI : DecidableEq (Subtype p):=Classical.decEq _
  obtain ⟨c,hc,H⟩:=cal_lower P p hi C μ g B N hB hN
  refine ⟨c,hc,fun t s hs=>?_⟩
  let M (i : I) (_ : ℕ):=(μ i).map (g i)
  have hpM : ∀ (i : I) (n : ℕ),IsProbabilityMeasure (M i n):=fun i _=>Measure.isProbabilityMeasure_map (measurable_of_countable (g i)).aemeasurable
  let Q:=calLaw μ g
  let R:=calLaw (fun i : Subtype p=>μ i.val) (fun i=>g i.val)
  have hp : MeasurePreserving (subcal (A:=V) p) Q R:=@restrict_preserving I V (fun i=>inferInstanceAs (MeasurableSpace (V i))) _ M hpM p _
  let T:=calEntropy (idMatrix (Subtype p)) (fun i=>C i.val) B (fun i=>μ i.val) (fun i=>g i.val) t (fun i=>s i.val)
  let U:=calEntropy P C N μ g t s
  haveI : IsProbabilityMeasure Q:=inferInstanceAs (IsProbabilityMeasure (calLaw μ g))
  haveI : IsProbabilityMeasure R:=inferInstanceAs (IsProbabilityMeasure (calLaw (fun i : Subtype p=>μ i.val) (fun i=>g i.val)))
  have hT:=fixed_integrable R (idMatrix (Subtype p)) (fun i=>C i.val) B (fun i=>μ i.val) (fun i=>g i.val) t (fun i=>s i.val) id measurable_id
  have h₁:=fixed_integrable Q (idMatrix (Subtype p)) (fun i=>C i.val) B (fun i=>μ i.val) (fun i=>g i.val) t (fun i=>s i.val) (subcal (A:=V) p) hp.measurable
  have h₂:=fixed_integrable Q P C N μ g t s id measurable_id
  exact integrate_comparison Q R (subcal (A:=V) p) hp T U c hT h₁ h₂ (H t s hs)
end MultiplicativeConvolutions.CalendarProjectedAverage
