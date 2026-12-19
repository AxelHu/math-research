import MultiplicativeConvolutions.ArmReadoutSplitting
import MultiplicativeConvolutions.IndependentProjectedGrid

/-! Uniform, finite-depth Section 7 projection estimate before averaging over calendars. No finite-entropy assumption on the discarded coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarProjectionLower
open Set Filter MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.DependentStoppedCalendarLaw MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CalendarSubtypeProducts MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.IndependentProjectedGrid MultiplicativeConvolutions.ArmReadoutSplitting
open MultiplicativeConvolutions.IdentityFullPrefixEntropy MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
def subcal {A : I→Type*} (p : I→Prop) (w : Flat A) : Flat (fun i : Subtype p=>A i):=fun z=>w (z.1,z.2)
set_option maxHeartbeats 900000 in
theorem cal_lower (P : J→I→ℝ) (p : I→Prop) (hi : Function.Injective (matrixLinear (matrixPart P p)))
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (B N : ℕ) (hB : ∀ i,(C i).D≤B) (hN : ∀ j,diameterBudget P C j≤N) :
    ∃ c : ℝ,0≤c ∧ ∀ (t : ℝ) (s : State I), (∀ i,|(s i).2|≤1) → ∀ cal : Flat V,
      calEntropy (idMatrix (Subtype p)) (fun i=>C i.val) B (fun i=>μ i.val) (fun i=>g i.val)
        t (fun i=>s i.val) (subcal p cal)≤calEntropy P C N μ g t s cal+c:=by
  letI : DecidableEq (Subtype p):=Classical.decEq _
  let A:=matrixLinear (matrixPart P p)
  let X:=Bundle (fun i : {i // ¬p i}=>m i)
  let Y:=Bundle (fun i : Subtype p=>m i)
  obtain ⟨c,hc,H⟩:=independent_translation (X:=X) (Y:=Y) A hi
  refine ⟨c,hc,fun t s hs cal=>?_⟩
  let M (i : I) (n : ℕ):=atomKernel (μ i) (g i) (cal (i,n))
  letI (i : I) (n : ℕ) : IsProbabilityMeasure (M i n):=inferInstanceAs (IsProbabilityMeasure (atomKernel (μ i) (g i) (cal (i,n))))
  let Q : Measure Y:=Measure.pi (fun i : Subtype p=>Measure.infinitePi (M i))
  let R : Measure X:=Measure.pi (fun i : {i // ¬p i}=>Measure.infinitePi (M i))
  let U : Y→Subtype p→ℝ:=arm (fun i=>C i.val) (fun i=>s i.val)
  let Z : X→J→ℝ:=(matrixRead (matrixPart P (fun i=>¬p i))) ∘ (arm (fun i=>C i.val) (fun i=>s i.val))
  have hU : Measurable U:=measurable_arm _ _
  have hZ : Measurable Z:=(measurable_matrixRead _).comp (measurable_arm _ _)
  let F (y : Y):=floorWord (radius B t) (fun i=>Real.exp t*U y i)
  let G (xy : X×Y):=floorWord (radius N t) (fun j=>Real.exp t*(A (U xy.2) j+Z xy.1 j))
  have hF : Measurable F:=(measurable_floorWord _).comp (measurable_pi_lambda _ (fun i=>measurable_const.mul ((measurable_pi_apply i).comp hU)))
  have hG : Measurable G:=(measurable_floorWord _).comp (measurable_pi_lambda _ (fun j=>measurable_const.mul
    ((((measurable_pi_apply j).comp ((measurable_matrixRead _).comp hU)).comp measurable_snd).add (((measurable_pi_apply j).comp hZ).comp measurable_fst))))
  have hK (y : Y) (i : Subtype p) : |Real.exp t*U y i|≤(radius B t:ℝ):=radius_mul ((abs_arm (fun i : Subtype p=>C i.val) (fun i=>s i.val) (fun i=>hs i.val) y i).trans (hB i)) t
  have hN' (x : X) (y : Y) (j : J) : |Real.exp t*(A (U y) j+Z x j)|≤(radius N t:ℝ):=radius_mul ((separate_bound P p C s hs y x j).trans (hN j)) t
  haveI : IsProbabilityMeasure Q:=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i : Subtype p=>Measure.infinitePi (M i))))
  haveI : IsProbabilityMeasure R:=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i : {i // ¬p i}=>Measure.infinitePi (M i))))
  have hh:=@H R Q (by infer_instance) (by infer_instance) U Z hU hZ (Real.exp t) (radius B t) (radius N t)
    (Eventually.of_forall hK)
    (fun x=>Eventually.of_forall (hN' x))
  have hcurry:=curry_preserving (fun i : Subtype p=>M i)
  have hsplit:=split_preserving M p
  let Hsub:=fun w : Letters (fun i : Subtype p=>m i)=>floorWord (radius B t)
    (fun i=>Real.exp t*obs (idMatrix (Subtype p)) (fun i=>C i.val) (fun i=>s i.val) w i)
  let Hfull:=fun w : Letters m=>floorWord (radius N t) (fun j=>Real.exp t*obs P C s w j)
  have hf : Hsub=F ∘ (CalendarSubtypeProducts.curry (A:=fun i : Subtype p=>Fin (m i))):=by
    funext w
    simp only [Hsub,obs,read_id]
    rfl
  have hg : Hfull=G ∘ (fun w : Letters m=>((fun i : {i // ¬p i}=>CalendarSubtypeProducts.curry (A:=fun i=>Fin (m i)) w i),(fun i : Subtype p=>CalendarSubtypeProducts.curry (A:=fun i=>Fin (m i)) w i))):=by
    funext w
    apply congrArg (floorWord _)
    funext j
    apply congrArg (Real.exp t*·)
    exact split_sum P p _ j
  change obsEntropy (Measure.infinitePi (fun z : Subtype p×ℕ=>M z.1 z.2)) Hsub≤
    obsEntropy (Measure.infinitePi (fun z : I×ℕ=>M z.1 z.2)) Hfull+c
  rw [hf,hg,obsEntropy_map _ hcurry hF,obsEntropy_map _ hsplit hG]
  exact hh
end MultiplicativeConvolutions.CalendarProjectionLower
