import MultiplicativeConvolutions.ClockAverageStationaryMean

/-! Harmonic maxima on the compact admissible state space. The
observable need not admit a smooth or continuous ambient extension. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactClockHarmonic

open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.ActualClockReachClosure
open MultiplicativeConvolutions.ClockHarmonicMaximum
open MultiplicativeConvolutions.ClockActualWordCut
open MultiplicativeConvolutions.ClockWordCylinder
open MultiplicativeConvolutions.ClockOutgoingWeights
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.LetterCountWords
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.ClockExpectationSemigroup
open MultiplicativeConvolutions.RealClockMarkovAverages
open MultiplicativeConvolutions.ActualPhysicalStationarity
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical BigOperators ENNReal
variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]

def liftObservable {G : Type*} (C : Set G) (f : C→ℝ) (z : G) : ℝ :=
  if h : z∈C then f ⟨z,h⟩ else 0

theorem measurable_liftObservable {G : Type*} [MeasurableSpace G] {C : Set G}
    (hC : MeasurableSet C) (f : C→ℝ) (hf : Measurable f) : Measurable (liftObservable C f) :=
  Measurable.dite hf measurable_const hC

theorem reachedAfter_in_stateSpace (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (B : I→ℝ) (hB : ∀ i j,clockDuration (s i) j≤B i)
    (v : clockGroup s) (hv : v∈clockStateSpace s B) :
    reachedAfter s v 0 ⊆ clockStateSpace s B := by
  intro y hy
  obtain ⟨t,ht,K,w,hw,rfl⟩ := hy
  let x : Path n := fun i=>pathOfWord (w i).val 0
  have hx : x∈prefixCylinder w :=
    (prefixCylinder_iff w x).mpr fun i=>prefix_pathOfWord (w i).val 0
  obtain ⟨M,hM⟩ := exists_nat_gt (t/a)
  let N := max K M
  have hN : t≤(N:ℝ)*a :=
    ((div_lt_iff₀ ha).mp hM).le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_max_right K M) ha.le)
  let w' : Words n N := fun i=>⟨(w i).val,
    boundedWords_mem.mpr ((boundedWords_mem.mp (w i).property).trans (le_max_left K M))⟩
  have hw' : w'∈goodWords s t v N :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
  have hvN := actualCut_bound s ha hA N t v x (fun i=>(stateSpace_delays s B v hv i).1) hN
  have he := actualWords_eq_of_mem s ha hA N t v w' hw' x hx hvN
  have htV : groupAdvance s ha hA t v x=v+wordShift s t w := by
    change groupAdvance s ha hA t v x=v+wordShift s t w'
    rw [←he]
    have hinj : Function.Injective (fun z : clockGroup s=>embedState z.val) := by
      intro u z h
      apply Subtype.ext
      simpa only [decode_embed] using congrArg decodeState h
    exact hinj ((embed_groupAdvance s hs ha hA t v x).trans
      (actualWords_translation s hs ha hA N t v x hvN))
  rw [←htV]
  exact groupAdvance_preserves_stateSpace s hs ha hA B hB v hv x ht

theorem nonnegative_harmonic_zero_on_stateSpace (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (p : ∀ i,Fin (n i)→ℝ) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0<p i j) (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    (b : ∀ i,Fin (n i)) (hB : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (b i))
    (v : clockGroup s) (hv : v∈clockStateSpace s (fun i=>clockDuration (s i) (b i)))
    (f : (clockStateSpace s (fun i=>clockDuration (s i) (b i)))→ℝ) (hf : Continuous f)
    (h0 : ∀ z,0≤f z)
    (hz : ∀ t,0≤t→expectReal s ha hA μ t (liftObservable _ f) v=0) :
    ∀ y : (clockStateSpace s (fun i=>clockDuration (s i) (b i))),f y=0 := by
  let B (i : I) := clockDuration (s i) (b i)
  let C := clockStateSpace s B
  let F := liftObservable C f
  have hC : IsClosed C := isClosed_closure
  have hF : Measurable F := measurable_liftObservable hC.measurableSet f hf.measurable
  have hF0 (z : clockGroup s) : 0≤F z := by
    unfold F liftObservable
    split
    · exact h0 _
    · rfl
  have hcont : IsCompact (Set.range f) := by
    letI : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_stateSpace s B)
    exact isCompact_range hf
  obtain ⟨M,hM⟩ := hcont.bddAbove
  have hFB (z : clockGroup s) : F z≤max 0 M := by
    unfold F liftObservable
    split
    · exact (hM (mem_range_self _)).trans (le_max_right _ _)
    · exact le_max_left _ _
  let Z : Set (clockGroup s) := Subtype.val '' {z : C | f z=0}
  have hZ : IsClosed Z := hC.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hf continuous_const)
  have hsub : reachedAfter s v 0 ⊆ Z := by
    intro y hy
    have hyC : y∈C := reachedAfter_in_stateSpace s hs ha hA B hB v hv hy
    refine ⟨⟨y,hyC⟩,?_,rfl⟩
    change f ⟨y,hyC⟩=0
    obtain ⟨t,ht,K,w,hw,rfl⟩ := hy
    obtain ⟨M',hM'⟩ := exists_nat_gt (t/a)
    let N := max K M'
    have htN : t≤(N:ℝ)*a :=
      ((div_lt_iff₀ ha).mp hM').le.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right K M') ha.le)
    let w' : Words n N := fun i=>⟨(w i).val,
      boundedWords_mem.mpr ((boundedWords_mem.mp (w i).property).trans (le_max_left K M'))⟩
    have hw' : w'∈goodWords s t v N :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
    let F' := fun z=>ENNReal.ofReal (F z)
    have hEN : expect s ha hA μ t F' v≠⊤ :=
      ((expectENN_bounded s ha hA μ t F v _ hFB).trans_lt ENNReal.ofReal_lt_top).ne
    have hE := hz t ht
    change expectReal s ha hA μ t F v=0 at hE
    rw [expectReal_eq_toReal s ha hA μ hs t F v hF hF0] at hE
    have be : expect s ha hA μ t F' v=0 := ((ENNReal.toReal_eq_zero_iff _).mp hE).resolve_right hEN
    have hPhys := expect_eq_physical s ha hA μ hs t F' v
    have hEq := actual_lintegral_eq_word_kernel s hs p μ (fun i j=>(hp i j).le) hμ
      ha hA N t v (fun i=>(stateSpace_delays s B v hv i).1) htN (extendObservable s F')
    have hk0 : kernel s p N t F' v=0 := by
      have hK : (fun z=>extendObservable s F' (embedState z.val))=F' :=
        funext (extendObservable_embed s F')
      rw [hK] at hEq
      exact hEq.symm.trans (hPhys.symm.trans be)
    have hk := kernel_zero_on_good_word s p hp N t v F' hk0 w' hw'
    change ENNReal.ofReal (F (v+wordShift s t w))=0 at hk
    have hl : F (v+wordShift s t w)=0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp hk) (hF0 _)
    unfold F liftObservable at hl
    rwa [dif_pos hyC] at hl
  intro y
  obtain ⟨z,hz,heq⟩ := closure_minimal hsub hZ
    (stateSpace_subset_reachClosure s (fun i j=>ha.trans_le (hA i j)) v b 0 y.property)
  exact (Subtype.ext heq : z=y) ▸ hz

end MultiplicativeConvolutions.CompactClockHarmonic
