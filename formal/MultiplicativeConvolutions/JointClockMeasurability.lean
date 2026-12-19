import MultiplicativeConvolutions.InvariantCompactClockState

/-! Measurable evolution jointly in continuous elapsed time, starting
state, and the infinite input paths. Needed for the time/path averages. -/
noncomputable section
namespace MultiplicativeConvolutions.JointClockMeasurability
open MeasureTheory Set
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.ClockHarmonicMaximum
open MultiplicativeConvolutions.InvariantCompactClockState
open scoped Classical
variable {I : Type*} {n : I→ℕ}

theorem measurable_joint_stateCut (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (i : I) :
    Measurable (fun p : ℝ×State I×Path n=>stateCut s ha hA p.1 p.2.1 p.2.2 i) := by
  have hC : Measurable (fun p : ℝ×State I×Path n=>p.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hx : Measurable (fun p : ℝ×State I×Path n=>p.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  exact measurable_selected_cut _ ha (hA i) hx (measurable_fst.sub hC.fst)

theorem measurable_joint_advance (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) :
    Measurable (fun p : ℝ×State I×Path n=>advance s ha hA p.1 p.2.1 p.2.2) := by
  apply measurable_pi_lambda
  intro i
  have hC : Measurable (fun p : ℝ×State I×Path n=>p.2.1 i) :=
    (measurable_pi_apply i).comp measurable_snd.fst
  have hx : Measurable (fun p : ℝ×State I×Path n=>p.2.2 i) :=
    (measurable_pi_apply i).comp measurable_snd.snd
  have he := measurable_of_measurable_index (measurable_joint_stateCut s ha hA i)
    (fun N p=>elapsed (clockDuration (s i)) (p.2.2 i) N)
    (fun N=>(measurable_elapsed _ N).comp hx)
  have hr := measurable_of_measurable_index (measurable_joint_stateCut s ha hA i)
    (fun N p=>prefixSlope (s i) (p.2.2 i) N)
    (fun N=>(measurable_prefixSlope _ N).comp hx)
  exact ((hC.fst.add he).sub measurable_fst).prodMk
    (((Real.continuous_exp.measurable.comp measurable_fst).mul hC.snd).mul hr)

def decodeState (c : State I) : ClockGroup I := fun i=>((c i).1,signBit (c i).2)

theorem measurable_decodeState : Measurable (decodeState (I:=I)) := by
  apply measurable_pi_lambda
  intro i
  have he := (measurable_pi_apply i : Measurable fun c : State I=>c i)
  have hs : Measurable signBit := by
    unfold signBit
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  exact he.fst.prodMk (hs.comp he.snd)

theorem signBit_signed_exp (z : ZMod 2) (d : ℝ) :
    signBit (signValue z*Real.exp (-d))=z := by
  have he := Real.exp_pos (-d)
  fin_cases z
  · change signBit (signValue (0:ZMod 2)*Real.exp (-d))=0
    simp [signBit,signValue,not_lt.mpr he.le]
  · change signBit (signValue (1:ZMod 2)*Real.exp (-d))=1
    simp [signBit,signValue,one_ne_zero,he]

theorem decode_embed (v : ClockGroup I) : decodeState (embedState v)=v := by
  funext i
  exact Prod.ext rfl (signBit_signed_exp (v i).2 (v i).1)

variable [Fintype I]
theorem measurable_joint_groupAdvance (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) :
    Measurable (fun p : ℝ×clockGroup s×Path n=>groupAdvance s ha hA p.1 p.2.1 p.2.2) := by
  have he : Measurable (fun p : ℝ×clockGroup s×Path n=>(p.1,embedState p.2.1.val,p.2.2)) :=
    measurable_fst.prodMk (((continuous_physical s).measurable.comp measurable_snd.fst).prodMk
      measurable_snd.snd)
  have H := measurable_decodeState.comp ((measurable_joint_advance s ha hA).comp he)
  have hEq : (fun p : ℝ×clockGroup s×Path n=>
      decodeState (advance s ha hA p.1 (embedState p.2.1.val) p.2.2)) =
      fun p=> (groupAdvance s ha hA p.1 p.2.1 p.2.2).val := by
    funext p
    rw [←embed_groupAdvance s hs ha hA,decode_embed]
  change Measurable (fun p : ℝ×clockGroup s×Path n=>
    decodeState (advance s ha hA p.1 (embedState p.2.1.val) p.2.2)) at H
  rw [hEq] at H
  exact H.subtype_mk

end MultiplicativeConvolutions.JointClockMeasurability
