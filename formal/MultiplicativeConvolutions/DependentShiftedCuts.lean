import MultiplicativeConvolutions.ActualRenewalState

/-! Finite measurable partition by actual stopped prefixes in arms
with different alphabets and different initial clock delays. -/
noncomputable section
namespace MultiplicativeConvolutions.DependentShiftedCuts
open Set Finset MeasureTheory
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.IndependentStoppedTails
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped ENNReal

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]

abbrev Joint (n K : I→ℕ) := ∀ i,Key (n i) (K i)

def stopCell {K : I→ℕ} (w : Joint n K) : Set (Path n) :=
  Set.univ.pi (fun i=>cell (w i).2)

def armTails {K : I→ℕ} (w : Joint n K) (x : Path n) : Path n :=
  fun i=>keyTail (w i).1.1 (x i)

omit [∀ i,NeZero (n i)] in
theorem measurable_stopCell {K : I→ℕ} (w : Joint n K) :
    MeasurableSet (stopCell w) :=
  MeasurableSet.univ_pi (fun i=>measurable_cell (w i).2)

omit [Fintype I] [∀ i,NeZero (n i)] in
theorem measurable_armTails {K : I→ℕ} (w : Joint n K) :
    Measurable (armTails w) :=
  measurable_pi_lambda _ fun i=>(measurable_keyTail (w i).1.1).comp (measurable_pi_apply i)

def shiftedGoodKeys (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (t : ℝ) (c : State I) (K : I→ℕ) :
    Finset (Joint n K) := by
  classical
  exact Finset.univ.filter fun w=>∀ i,w i∈goodKeys (clockDuration (s i)) ha (hA i) (t-(c i).1) (K i)

theorem shifted_cut_partition (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (t : ℝ) (c : State I) (K : I→ℕ)
    (hK : ∀ i,t-(c i).1≤((K i):ℝ)*a) :
    (⋃ w∈shiftedGoodKeys s ha hA t c K,stopCell w)=Set.univ ∧
      Set.PairwiseDisjoint (shiftedGoodKeys s ha hA t c K : Set (Joint n K)) stopCell := by
  classical
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    have H (i : I) : ∃ w∈goodKeys (clockDuration (s i)) ha (hA i) (t-(c i).1) (K i),x i∈cell w.2 := by
      have h : x i∈⋃ w∈goodKeys (clockDuration (s i)) ha (hA i) (t-(c i).1) (K i),cell w.2 := by
        rw [(stopped_partition _ ha (hA i) (hK i)).1]
        trivial
      simpa only [Set.mem_iUnion,exists_prop] using h
    choose w hw hx using H
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,fun i _=>hx i⟩⟩
  · intro v hv w hw hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hne
    funext i
    by_contra! H
    have dis := (stopped_partition _ ha (hA i) (hK i)).2
      ((Finset.mem_filter.mp hv).2 i) ((Finset.mem_filter.mp hw).2 i) H
    exact (Set.disjoint_left.mp dis) (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i))

theorem same_state_on_key (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ i j,a≤clockDuration (s i) j) (t : ℝ) (c : State I) {K : I→ℕ} {w : Joint n K}
    (hw : w∈shiftedGoodKeys s ha hA t c K) {x : Path n} (hx : x∈stopCell w) :
    advance s ha hA t c x=advance s ha hA t c (fun i=>extend (w i)) ∧
      unused s ha hA t c x=armTails w x := by
  have hw' (i : I) := (Finset.mem_filter.mp hw).2 i
  have hc (i : I) : stateCut s ha hA t c x i=(w i).1.1 :=
    cell_cut_eq (clockDuration (s i)) ha (hA i) (hw' i) (hx i (Set.mem_univ i))
  have hd (i : I) : stateCut s ha hA t c (fun i=>extend (w i)) i=(w i).1.1 :=
    (Finset.mem_filter.mp (hw' i)).2
  constructor
  · funext i
    have hAg : ∀ j<(w i).1.1,x i j=extend (w i) j := by
      intro j hj
      rw [StoppedCylinders.extend,dif_pos hj]
      exact (mem_cell_iff _ _).mp (hx i (Set.mem_univ i)) ⟨j,hj⟩
    have hs : prefixSlope (s i) (x i) (w i).1.1=prefixSlope (s i) (extend (w i)) (w i).1.1 :=
      Finset.prod_congr rfl fun j hj=>congrArg (s i) (hAg _ (Finset.mem_range.mp hj))
    simp only [advance,hc,hd,
      elapsed_agree (clockDuration (s i)) hAg,hs]
  · funext i j
    simp only [unused,armTails,keyTail,hc]

omit [∀ i,NeZero (n i)] in
theorem armTails_restrict_map (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    {K : I→ℕ} (w : Joint n K) :
    let P := Measure.pi (fun i=>law (μ i))
    (P.restrict (stopCell w)).map (armTails w)=P (stopCell w) • P := by
  dsimp only [stopCell]
  unfold armTails
  rw [Measure.restrict_pi_pi,Measure.pi_map_pi (fun i=>(measurable_keyTail (w i).1.1).aemeasurable)]
  have H : (fun i=>((law (μ i)).restrict (cell (w i).2)).map (keyTail (w i).1.1)) =
      (fun i=>law (μ i) (cell (w i).2) • law (μ i)) :=
    funext fun i=>tail_map_restrict_cell (μ i) (w i).2
  rw [H,Measure.pi_pi]
  haveI (i : I) : IsFiniteMeasure (law (μ i) (cell (w i).2) • law (μ i)) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact measure_lt_top _ _
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _=>by rw [Measure.smul_apply,smul_eq_mul]

end MultiplicativeConvolutions.DependentShiftedCuts
