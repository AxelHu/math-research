import MultiplicativeConvolutions.CompactCalendarExponentialTail
import MultiplicativeConvolutions.JointUniformCalendarEvent
import MultiplicativeConvolutions.CompactCalendarBlockConcentration
import MultiplicativeConvolutions.BlockMarginChoice
import MultiplicativeConvolutions.OriginalCalendarSumTail
import MultiplicativeConvolutions.ClockObservationFiniteNet
import Mathlib.MeasureTheory.Measure.Real
import MultiplicativeConvolutions.JointCalendarRunMeasurable
import MultiplicativeConvolutions.OriginalCenterBlockAzuma

/-! Fixed-readout lower-tail concentration for actual full calendar
entropy: a finite sum of original stopped center entropies controls
the real-depth full original label. -/
noncomputable section
namespace MultiplicativeConvolutions.JointUniformCalendarTail

open Set Filter MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.OriginalStoppedConditionalMean
open MultiplicativeConvolutions.OriginalCalendarCenterDrift
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.CalendarRunOriginalPath
open MultiplicativeConvolutions.OriginalCenterBlockAzuma
open MultiplicativeConvolutions.JointCalendarRunMeasurable
open Topology
open MultiplicativeConvolutions.ClockObservationFiniteNet
open MultiplicativeConvolutions.OriginalCalendarSumTail
open MultiplicativeConvolutions.BlockTailScaling
open MultiplicativeConvolutions.BlockMarginChoice
open MultiplicativeConvolutions.CompactCalendarBlockConcentration
open MultiplicativeConvolutions.JointUniformCalendarEvent
open MultiplicativeConvolutions.CompactCalendarExponentialTail
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s b : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
  (hs₀ : ∀ i j,0 < |s i j|)




set_option maxHeartbeats 1200000 in
include hMaps hde hs hs₀ hδ hD hE in
theorem joint_compact_calendar_exponential_tail (K : Set (J→I→ℝ)) (hK : IsCompact K)
    (hBudget : ∀ P∈K,∀ j,diameterBudget P C j≤B) (u v D M : ℝ)
    (hu : 0≤u) (huv : u<v) (hvD : v<D) (hM : 0≤M)
    (S : Set (State I)) (hState : ∀ c₀∈S,validSlope c₀ ∧ ∀ i,0≤(c₀ i).1)
    (hLow : ∀ P∈K,∀ c₀∈S,∀ (r : ℝ),0≤r→∀ (i : ℕ) (x : Path m),
      D*r-M≤averageEntropy P C B μ g r (advance s hδ hD ((i:ℝ)*r) c₀ x)) :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ (t : ℝ),0≤t→
      ∃ U : Set (State I×Flat V),MeasurableSet U ∧ ∀ c₀∈S,
        (calLaw μ g).real (Prod.mk c₀ ⁻¹' U)≤A*Real.exp (-c*t) ∧
        ∀ cal,(c₀,cal)∉U→∀ P∈K,u*t≤calEntropy P C B μ g t c₀ cal := by
  let L := M+blockCost J B+centerCost J B+centerCost J 1+centerCost J B
  have hC (n : ℕ) : 0≤centerCost J n := Real.log_natCast_nonneg _
  have hL : 0≤L := by unfold L; linarith only [hM,blockCost_nonneg (J:=J) B,hC B,hC 1]
  obtain ⟨r,η,t₀,hr,hη,ht₀,hChoose⟩ := choose_block_margin u v D L hu huv hvD hL
  let a := D*r-M
  let W := logGridSize J B r+1
  have hW : 0<W := by
    have h : 0≤logGridSize J B r := Real.log_natCast_nonneg _
    unfold W
    linarith only [h]
  let c := η^2/(4*r*W^2)
  have hc : 0<c := by unfold c; positivity
  obtain ⟨n,hNet⟩ := jointly_measurable_compact_calendar_block_event C B μ g e σ hδ hE s b hD hMaps hde hs hs₀
    K hK hBudget r a η hr hη.le
  let A := (n:ℝ)+Real.exp (c*t₀)
  have hA : 0<A := by unfold A; exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Real.exp_pos _)
  refine ⟨A,c,hA,hc,?_⟩
  intro t ht
  by_cases h : t₀≤t
  · let N := ⌊t/r⌋₊
    have hN := hChoose t h
    have hTarget : u*t+(N:ℝ)*(blockCost J B+centerCost J B+centerCost J 1) ≤
        (a-centerCost J B-η)*(N:ℝ) := by
      have H : u*t+(N:ℝ)*L≤(r*D-η)*(N:ℝ) := hN.2.2
      dsimp only [L,a] at H ⊢
      nlinarith only [H]
    obtain ⟨U,hU,hAll⟩ := hNet t (u*t) ht N hN.2.1 hTarget
    have hExp : Real.exp (-(η*N)^2/(2*N*W^2))≤Real.exp (-c*t) :=
      exponential_from_blocks r t η W hr hη hW (ht₀.trans h)
    refine ⟨U,hU,?_⟩
    intro c₀ hc₀
    have hS := hState c₀ hc₀
    have ⟨hMeasure,hGood⟩ := hAll c₀ hS.1 hS.2 (fun P hP i x=>hLow P hP c₀ hc₀ r hr.le i x)
    refine ⟨hMeasure.trans ((mul_le_mul_of_nonneg_left hExp (Nat.cast_nonneg n)).trans ?_),hGood⟩
    unfold A
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le
  · refine ⟨univ,MeasurableSet.univ,fun c₀ _=>⟨?_,fun cal hn=>False.elim (hn trivial)⟩⟩
    rw [preimage_univ,probReal_univ]
    have h1 : 1≤Real.exp (c*t₀)*Real.exp (-c*t) := by
      rw [←Real.exp_add,←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg n)) (Real.exp_pos _).le)

end MultiplicativeConvolutions.JointUniformCalendarTail
