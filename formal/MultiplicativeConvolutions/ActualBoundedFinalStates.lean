import MultiplicativeConvolutions.TrueCylinderResampling
import MultiplicativeConvolutions.FiniteClockStateCounts
import MultiplicativeConvolutions.ActualStateCylinder

/-! The set used for the state union bound has polynomial cardinality
and contains ONLY uniformly invertible physical states. On an actual
prefix the raw affine law is at the exact scale exp(-t), with this very
state as its linear part. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualBoundedFinalStates
open Set Filter MeasureTheory Finset
open MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.RootClockCylinders
open MultiplicativeConvolutions.ActualStateCylinder
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.FiniteClockStateCounts
open MultiplicativeConvolutions.CompactSubsystemCoding
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ}
def origin (I : Type*) : State I := fun _=>(0,1)
def valid (W : ℝ) (c : State I) := ∀ i,Real.exp (-W)≤|(c i).2| ∧ |(c i).2|≤1
def allowed (s : ∀ i,Fin (m i)→ℝ) (t a W : ℝ) := (possibleStates s t (origin I) ⌈t/a⌉₊).filter (valid W)

theorem allowed_card (s : ∀ i,Fin (m i)→ℝ) (t a W : ℝ) :
    (allowed s t a W).card≤(⌈t/a⌉₊+1)^(∑ i,m i) :=
  (Finset.card_filter_le _ _).trans (possibleStates_card _ _ _ _)

theorem allowed_valid (s : ∀ i,Fin (m i)→ℝ) (t a W : ℝ) {c : State I} (hc : c∈allowed s t a W) :
    valid W c := (Finset.mem_filter.mp hc).2

theorem actual_allowed (s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0<abs (s i j))
    {a W : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hW₀ : 0≤W) (hW : ∀ i j,clockDuration (s i) j≤W)
    (t : ℝ) (ht : 0≤t) (x : Path m) : advance s ha hA t (origin I) x∈allowed s t a W := by
  apply Finset.mem_filter.mpr
  constructor
  · apply advance_in_possibleStates
    intro i
    change t-0≤_
    rw [sub_zero]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  · intro i
    have hd := advance_retains_overshoot s ha hA (fun _=>W) hW (origin I) (fun _=>hW₀) ht x i
    rw [advance_retains_physical_magnitude s ha hA hs (origin I) (fun _=>by simp [origin]) t x i]
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg hd.2),Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.1)⟩

omit [Fintype I] in
theorem true_affine_scale {E : I→Set ℝ} (C : ∀ i,CodingData (E i) (m i)) (s : ∀ i,Fin (m i)→ℝ)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (t : ℝ) (x : Path m) (u : I→ℝ) (i : I) :
    rootAffine C s ha hA t x u i=wordMap (C i).S (rootCut s ha hA t x i) (x i) 0+
      Real.exp (-t)*(advance s ha hA t (origin I) x i).2*u i := by
  change _=_+Real.exp (-t)*(Real.exp t*1*prefixSlope (s i) (x i) (stateCut s ha hA t (origin I) x i))*u i
  rw [show stateCut s ha hA t (origin I) x i=rootCut s ha hA t x i by simp [stateCut,rootCut,origin]]
  simp only [rootAffine,mul_one,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
end MultiplicativeConvolutions.ActualBoundedFinalStates
