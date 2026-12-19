import MultiplicativeConvolutions.ClockHarmonicMaximum
import MultiplicativeConvolutions.JointClockMeasurability
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Extend any continuous observable on the compact signed clock space
through its actual physical embedding, preserving positive bounds.
No continuity is imposed on a merely measurable clock transition. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactClockObservableExtension

open Set Topology
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.ClockHarmonicMaximum
open MultiplicativeConvolutions.JointClockMeasurability
open scoped Classical BoundedContinuousFunction
variable {I : Type*} [Fintype I] {n : I→ℕ}

theorem compact_observable_extension (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ)
    (f : (clockStateSpace s B)→ℝ) (hf : Continuous f) (M : ℝ) (hM : 0≤M)
    (h0 : ∀ z,0≤f z) (hb : ∀ z,f z≤M) :
    ∃ F : clockGroup s→ℝ, Continuous F ∧ (∀ z,0≤F z) ∧
      (∀ z,F z≤M) ∧ (∀ z : clockStateSpace s B,F z.val=f z) := by
  let C := clockStateSpace s B
  letI : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_stateSpace s B)
  let e (z : C) := embedState z.val.val
  have he : Continuous e := (continuous_physical s).comp continuous_subtype_val
  have hInj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    simpa only [e,decode_embed] using congrArg decodeState h
  obtain ⟨G,hG⟩ := ContinuousMap.exists_extension' (he.isClosedEmbedding hInj)
    (⟨f,hf⟩ : C(C,ℝ))
  let F (z : clockGroup s) := max 0 (min M (G (embedState z.val)))
  have hcont : Continuous F :=
    continuous_const.max (continuous_const.min (G.continuous.comp (continuous_physical s)))
  refine ⟨F,hcont,fun z=>le_max_left _ _, fun z=>max_le hM (min_le_left _ _),fun z=>?_⟩
  have heq : G (embedState z.val.val)=f z := congrFun hG z
  simp only [F,heq,min_eq_right (hb z),max_eq_right (h0 z)]

end MultiplicativeConvolutions.CompactClockObservableExtension
