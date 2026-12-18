import ConditionalPowers.OrdinaryStop
import Mathlib.Tactic

/-! The product stop reads different numbers of letters on distinct
arms. Its complete stopping event fixes precisely those finitely
many coordinates, and the simultaneous unused tails retain the
original product distribution. -/
noncomputable section
namespace ConditionalPowers.ProductClockStop
open MeasureTheory Measure Set Finset ProbabilityTheory IndependentSuffix OrdinaryStop
open Real EntropyObservations EntropyFromLabels MeasureLabelEntropy
variable {J A : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace A]

def readTuple (d : J→A→ℝ) (t : J→ℝ) (N : ℕ)
    (hN : ∀ j x,t j≤elapsed (d j) x N) (pad : J→A) (x : J×ℕ→A) : J→Word A N :=
  fun j=>stoppedWord (d j) (t j) N (hN j) (pad j) (fun i=>x (j,i))

def prefixCoords (n : J→ℕ) : Finset (J×ℕ) :=
  Finset.univ.biUnion (fun j => (Finset.range (n j)).image (Prod.mk j))

theorem prefixCoords_mem (n : J→ℕ) (j : J) (i : ℕ) :
    (j,i)∈prefixCoords n ↔ i<n j := by
  unfold prefixCoords
  constructor
  · intro h
    obtain ⟨j',_,h'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i',hi',he⟩ := Finset.mem_image.mp h'
    have hj : j'=j := congrArg Prod.fst he
    have hi : i'=i := congrArg Prod.snd he
    simpa only [hj,hi] using Finset.mem_range.mp hi'
  · intro h
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,
      Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,rfl⟩⟩

omit [Fintype J] [DecidableEq J] in
def dropCoords (n : J→ℕ) : (J×ℕ) ↪ (J×ℕ) :=
  ⟨fun q=>(q.1,n q.1+q.2),by
    rintro ⟨j,i⟩ ⟨k,l⟩ h
    have e : j=k := congrArg Prod.fst h
    subst k
    exact Prod.ext rfl (Nat.add_left_cancel (congrArg Prod.snd h))⟩

omit [Fintype J] [DecidableEq J] in
theorem tuple_measurable [Fintype A] [MeasurableSingletonClass A]
    (d : J→A→ℝ) (t : J→ℝ) (N : ℕ)
    (hN : ∀ j x,t j≤elapsed (d j) x N) (pad : J→A) :
    Measurable (readTuple d t N hN pad) :=
  measurable_pi_lambda _ (fun j=>
    (stop_measurable (d j) (t j) N (hN j) (pad j)).comp
      (measurable_pi_lambda _ fun i=>measurable_pi_apply (j,i)))

omit [MeasurableSpace A] in
theorem tuple_fiber
    (d : J→A→ℝ) (t : J→ℝ) (N : ℕ)
    (hN : ∀ j x,t j≤elapsed (d j) x N) (pad : J→A) (x : J×ℕ→A) :
    let w := readTuple d t N hN pad x
    readTuple d t N hN pad ⁻¹' {w}=
      (prefixCoords (fun j=>(w j).1.val):Set (J×ℕ)).pi (fun q=>{x q}) := by
  dsimp only
  ext y
  change readTuple d t N hN pad y=readTuple d t N hN pad x ↔ _
  have hEq (j : J) : (readTuple d t N hN pad y j=readTuple d t N hN pad x j) ↔
      ∀ i : Fin ((readTuple d t N hN pad x j).1.val),y (j,i)=x (j,i) := by
    have e := congrArg ((fun i=>y (j,i))∈·)
      (stop_fiber (d j) (t j) N (hN j) (pad j) (fun i=>x (j,i)))
    exact Iff.of_eq e
  constructor
  · intro h q hq
    rcases q with ⟨j,i⟩
    have hi := (prefixCoords_mem _ _ _).mp hq
    exact (hEq j).mp (congrFun h j) ⟨i,hi⟩
  · intro h
    funext j
    apply (hEq j).mpr
    intro i
    exact h (j,i) ((prefixCoords_mem _ _ _).mpr i.isLt)

theorem tuple_conditioned_tail
    [MeasurableSingletonClass A] (p : J→Measure A) [∀ j,IsProbabilityMeasure (p j)]
    (d : J→A→ℝ) (t : J→ℝ) (N : ℕ)
    (hN : ∀ j x,t j≤elapsed (d j) x N) (pad : J→A) (w : J→Word A N)
    (hW : (infinitePi (fun q : J×ℕ=>p q.1)) (readTuple d t N hN pad ⁻¹' {w}) ≠ 0) :
    (ProbabilityTheory.cond (infinitePi (fun q : J×ℕ=>p q.1))
      (readTuple d t N hN pad ⁻¹' {w})).map (atCoords (dropCoords (fun j=>(w j).1.val))) =
        infinitePi (fun q : J×ℕ=>p q.1) := by
  classical
  obtain ⟨x,hx⟩ : (readTuple d t N hN pad ⁻¹' {w}).Nonempty :=
    nonempty_of_measure_ne_zero hW
  have e : readTuple d t N hN pad x=w := hx
  subst w
  rw [tuple_fiber] at hW ⊢
  let n (j : J) := (readTuple d t N hN pad x j).1.val
  have hD (q : J×ℕ) : (dropCoords n) q∉prefixCoords n := by
    rcases q with ⟨j,k⟩
    rw [prefixCoords_mem]
    change ¬n j+k<n j
    omega
  exact independent_suffix (fun q : J×ℕ=>p q.1) (prefixCoords n) (fun q=>{x q})
    (fun q _=>measurableSet_singleton _) (dropCoords n) hD hW

omit [Fintype J] [DecidableEq J] [MeasurableSpace A] in
theorem common_time_horizon (d : J→A→ℝ) (t : J→ℝ) {δ T : ℝ}
    (hδ : 0<δ) (hD : ∀ j a,δ≤d j a) (hT : ∀ j,t j≤T) :
    ∃ N : ℕ,∀ j x,t j≤elapsed (d j) x N := by
  obtain ⟨N,hN⟩ := exists_nat_ge (T/δ)
  exact ⟨N,fun j x=>(hT j).trans (((div_le_iff₀ hδ).mp hN).trans
    (elapsed_lower (d j) x N δ (hD j)))⟩

/-- The block entropy inequality on the original infinite product
address law with a true simultaneous clock stop. All clocks may
use different real thresholds and letter durations. Only the
three geometrical bounded-ambiguity comparisons are assumptions. -/
theorem actual_product_clock_entropy_block
    {C F I : Type*} [Fintype C] [Fintype F] [Fintype I]
    [MeasurableSpace C] [MeasurableSpace F] [MeasurableSpace I]
    [MeasurableSingletonClass C] [MeasurableSingletonClass F] [MeasurableSingletonClass I]
    [Fintype A] [MeasurableSingletonClass A] (p : J→Measure A) [∀ j,IsProbabilityMeasure (p j)]
    (d : J→A→ℝ) (t : J→ℝ) (N : ℕ)
    (hN : ∀ j x,t j≤elapsed (d j) x N) (pad : J→A)
    (coarse : (J×ℕ→A)→C) (fine : (J×ℕ→A)→F)
    (hc : Measurable coarse) (hf : Measurable fine)
    (g : (J→Word A N)→(J×ℕ→A)→I) (hg : ∀ w,Measurable (g w))
    (A₀ : (J→Word A N)→F→Finset I) {B₀ : ℝ} (hB₀ : 0<B₀)
    (hC₀ : ∀ w f,((A₀ w f).card:ℝ)≤B₀)
    (hA : ∀ w x,readTuple d t N hN pad x=w →
      g w (atCoords (dropCoords (fun j=>(w j).1.val)) x)∈A₀ w (fine x))
    (Wc : (J→Word A N)→Finset C) (Fc : F→Finset C) {B K : ℝ}
    (hB : 0<B) (hK : 0<K) (hWc : ∀ w,((Wc w).card:ℝ)≤B) (hFc : ∀ f,((Fc f).card:ℝ)≤K)
    (hW : ∀ᵐ x ∂(infinitePi (fun q : J×ℕ=>p q.1)),coarse x∈Wc (readTuple d t N hN pad x))
    (hF : ∀ᵐ x ∂(infinitePi (fun q : J×ℕ=>p q.1)),coarse x∈Fc (fine x)) :
    let μ := infinitePi (fun q : J×ℕ=>p q.1)
    entropy μ coarse+(∑ w,labelProbability μ (readTuple d t N hN pad) w*entropy μ (g w))-
      log B₀-log B-log K≤entropy μ fine := by
  dsimp only
  exact actual_prefix_block_bound _ _ (readTuple d t N hN pad) coarse fine
    (tuple_measurable d t N hN pad) hc hf (fun w=>atCoords (dropCoords (fun j=>(w j).1.val))) g
    (fun _=>atCoords_measurable _) hg (tuple_conditioned_tail p d t N hN pad)
    A₀ hB₀ hC₀ hA Wc Fc hB hK hWc hFc hW hF

#print axioms tuple_measurable
#print axioms tuple_fiber
#print axioms tuple_conditioned_tail
#print axioms common_time_horizon
#print axioms actual_product_clock_entropy_block
end ConditionalPowers.ProductClockStop
