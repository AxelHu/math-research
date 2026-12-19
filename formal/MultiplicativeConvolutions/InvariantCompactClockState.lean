import MultiplicativeConvolutions.CompactClockStateSpace
import MultiplicativeConvolutions.ClockHarmonicMaximum

/-! Positive time moves a compact admissible clock state into the exact
half-open delay band. Zero time is the identity, including boundary
states. Thus every original transition stays in the compact state space. -/
noncomputable section
namespace MultiplicativeConvolutions.InvariantCompactClockState

open Set
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualStateCylinder
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.ClockHarmonicMaximum
open scoped Classical
variable {I : Type*} [Fintype I] {n : I→ℕ}

def groupAdvance (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (t : ℝ) (v : clockGroup s) (x : Path n) : clockGroup s :=
  ⟨shiftByWords s t v.val x (stateCut s ha hA t (embedState v.val) x),
    shiftByWords_mem s t v.val v.property x _⟩

theorem embed_groupAdvance (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (t : ℝ) (v : clockGroup s) (x : Path n) :
    embedState (groupAdvance s ha hA t v x).val=advance s ha hA t (embedState v.val) x :=
  (actual_clockGroup_advance s hs ha hA t v.val x).symm

omit [Fintype I] in
theorem stateSpace_delays (s : ∀ i,Fin (n i)→ℝ) (B : I→ℝ) (v : clockGroup s)
    (hv : v∈clockStateSpace s B) : ∀ i,0≤delay s i v ∧ delay s i v≤B i := by
  have hc := (isCompact_coordinateBox s B).isClosed
  have he : clockInteriorBand s B ⊆ coordinateBox s B := by
    intro z hz i _
    exact ⟨⟨(hz i).1,(hz i).2.le⟩,trivial⟩
  have hh := closure_minimal he hc hv
  exact fun i=>(hh i trivial).1

theorem groupAdvance_zero (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (v : clockGroup s) (x : Path n)
    (hv : ∀ i,0≤delay s i v) : groupAdvance s ha hA 0 v x=v := by
  have hc (i : I) : stateCut s ha hA 0 (embedState v.val) x i=0 := by
    have he : 0-(embedState v.val i).1≤elapsed (clockDuration (s i)) (x i) 0 := by
      simpa [elapsed,embedState] using neg_nonpos.mpr (hv i)
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_cut _ ha (hA i) _ _) he)
  apply Subtype.ext
  change shiftByWords s 0 v.val x _=v.val
  have h0 : SignedClockGroup.diagonal (I:=I) 0=0 := rfl
  simp [shiftByWords,hc,h0]

theorem groupAdvance_strict_upper (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (B : I→ℝ)
    (hB : ∀ i j,clockDuration (s i) j≤B i) (v : clockGroup s)
    (hv : ∀ i,delay s i v≤B i) (x : Path n) {t : ℝ} (ht : 0<t) :
    groupAdvance s ha hA t v x∈clockInteriorBand s B := by
  intro i
  change 0≤(embedState (groupAdvance s ha hA t v x).val i).1 ∧
    (embedState (groupAdvance s ha hA t v x).val i).1<B i
  rw [embed_groupAdvance s hs ha hA]
  refine ⟨(advance_retains_overshoot s ha hA B hB _ hv ht.le x i).1,?_⟩
  let N := stateCut s ha hA t (embedState v.val) x i
  change delay s i v+elapsed (clockDuration (s i)) (x i) N-t < B i
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hN]
    have he : elapsed (clockDuration (s i)) (x i) 0=0 := by simp [elapsed]
    rw [he]
    linarith [hv i]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hh := firstCut_earlier (clockDuration (s i)) ha (hA i) (t-delay s i v)
      (x:=x i) (k:=k) (by change k<N; omega)
    rw [hk,elapsed_succ]
    linarith [hB i (x i k)]

theorem groupAdvance_preserves_stateSpace (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (B : I→ℝ) (hB : ∀ i j,clockDuration (s i) j≤B i)
    (v : clockGroup s) (hv : v∈clockStateSpace s B) (x : Path n) {t : ℝ} (ht : 0≤t) :
    groupAdvance s ha hA t v x∈clockStateSpace s B := by
  rcases eq_or_lt_of_le ht with rfl|ht
  · rw [groupAdvance_zero s ha hA v x (fun i=>(stateSpace_delays s B v hv i).1)]
    exact hv
  · exact subset_closure (groupAdvance_strict_upper s hs ha hA B hB v
      (fun i=>(stateSpace_delays s B v hv i).2) x ht)

end MultiplicativeConvolutions.InvariantCompactClockState
