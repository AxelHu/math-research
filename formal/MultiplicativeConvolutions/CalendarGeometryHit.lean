import MultiplicativeConvolutions.CalendarBlockEntropySum
import MultiplicativeConvolutions.FiniteHitLIntegral
import MultiplicativeConvolutions.PathwiseCalendarCenterEntropy
import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! On every supported calendar, the entropy of the full readout
dominates the sum of actual stopped center-label entropies, with
one uniform loss per block. The leftover depth need not be integral. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarGeometryHit

open Set Filter MeasureTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.CalendarBlockCenterEntropy
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.PathwiseCalendarCenterEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.FiniteHitLIntegral
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.RevealedClockDeterminesStop
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
    (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)


variable [∀ i,NeZero (m i)]
    (s b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
    (hs₀ : ∀ i j,0 < |s i j|) (hD : ∀ i j,δ≤clockDuration (s i) j)

omit [Fintype J] in
include hMaps hde hs hD in
theorem supported_calendar_observation_split (r : ℝ) (c₀ : State I) (cal : Flat V)
    (hSup : supportedCalendar μ g cal) :
    let k := calCut e hδ hE r (fun i=>(c₀ i).1) cal
    let c₁ := nextCalState e σ hδ hE r c₀ cal
    ∀ᵐ x ∂productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal,∀ j,
      obs P C c₀ x j=matrixRead P (centerFromWord C c₀ (pre k x)) j+
        Real.exp (-r)*obs P C c₁ (rest k x) j := by
  intro k c₁
  filter_upwards [posterior_support_pointwise μ g cal hSup] with x hx j
  have hCut (i : I) : stateCut s hδ hD r c₀ (fun i j=>x (i,j)) i=k i :=
    firstCut_eq_of_letterwise (clockDuration (s i)) (e i) (fun j=>x (i,j))
      (fun j=>cal (i,j)) hδ (hD i) (hE i) (fun j=>by rw [hde,hx (i,j)]) _
  have hRead := actual_affine_after_cut C b s hMaps hδ hD r c₀ x k hCut
  rw [nextCalState_exact g s e σ hde hs hδ hD hE r c₀ cal x hx] at hRead
  unfold obs
  rw [←matrixRead_add_scaled]
  congr 1
  funext i
  exact hRead i

omit [Fintype I] [Fintype J] [∀ i,NeZero (m i)] in
def coordinateHit (d : ℝ) (y : J→ℝ) (v : J→ℝ) : Prop :=
  ∀ j, |v j-y j|≤Real.exp (-d)

omit [Fintype I] [∀ i,NeZero (m i)] in
theorem measurableSet_coordinateHit_preimage {X : Type*} [MeasurableSpace X]
    (f : X→J→ℝ) (hf : Measurable f) (d : ℝ) (y : J→ℝ) :
    MeasurableSet {x|coordinateHit d y (f x)} := by
  rw [show {x|coordinateHit d y (f x)}=⋂ j,{x| |f x j-y j|≤Real.exp (-d)} by
    ext x
    simp only [mem_setOf_eq,mem_iInter,coordinateHit]]
  exact MeasurableSet.iInter fun j=>measurableSet_le
    (continuous_abs.measurable.comp (((measurable_pi_apply j).comp hf).sub_const (y j))) measurable_const

omit [Fintype I] [Fintype J] [∀ i,NeZero (m i)] in
theorem coordinateHit_rescale (r d : ℝ) (v z y : J→ℝ) :
    coordinateHit d y (fun j=>v j+Real.exp (-r)*z j) ↔
      coordinateHit (d-r) (fun j=>Real.exp r*(y j-v j)) z := by
  have hExp : Real.exp r*Real.exp (-r)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hE (j : J) : Real.exp r*(v j+Real.exp (-r)*z j-y j)=z j-Real.exp r*(y j-v j) := by
    calc
      _ = (Real.exp r*Real.exp (-r))*z j-Real.exp r*(y j-v j) := by ring
      _ = _ := by rw [hExp,one_mul]
  unfold coordinateHit
  constructor
  · intro h j
    rw [←hE,abs_mul,abs_of_pos (Real.exp_pos _),show -(d-r)=r+(-d) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (h j) (Real.exp_pos _).le
  · intro h j
    specialize h j
    rw [←hE,abs_mul,abs_of_pos (Real.exp_pos _),show -(d-r)=r+(-d) by ring,Real.exp_add] at h
    exact le_of_mul_le_mul_left h (Real.exp_pos _)

omit [Fintype I] [∀ i,NeZero (m i)] in
theorem allowedGridWords_of_actual_hit (r d : ℝ) (hrd : r≤d) (v z y : J→ℝ)
    (hZ : ∀ j,|z j|≤B) (hHit : coordinateHit d y (fun j=>v j+Real.exp (-r)*z j)) :
    floorWord (radius B r) (fun j=>Real.exp r*v j)∈allowedGridWords (radius B r) B (Real.exp r) y := by
  have hQ : Real.exp r*Real.exp (-r)≤1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hR : Real.exp r*Real.exp (-d)≤1 := by
    rw [←Real.exp_add,←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith only [hrd]
  exact floorWord_mem_allowedGridWords _ _ (Real.exp_pos _) (Real.exp_pos _).le hQ hR v z y hZ hHit

end MultiplicativeConvolutions.CalendarGeometryHit
