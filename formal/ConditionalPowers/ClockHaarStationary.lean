import ConditionalPowers.ClockHaarMass
import ConditionalPowers.ProductClockEquilibrium
import Mathlib.Tactic

/-! The normalized survival law is stationary for the verified
finite-word transports on the actual closed joint subgroup. The recursion
indexes by reversed words, but the rotations in each transport are
multiplied in chronological order, even in a noncommutative group. -/
noncomputable section
namespace ConditionalPowers.ClockHaarStationary
open MeasureTheory Measure Set Filter Topology Multiplicative
open ClockHaarMass ClockDensityNormalization ClockReachable ClockWordGroup JointClockSemigroup
open RealClockStationary ProductClockEquilibrium ClockReturnWords ReverseClockWords
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)]
variable [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

def liftWord (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (t : ℝ) (w : ∀ i,List (A i)) : clockSubgroup d U :=
  ⟨element d U t w,Subgroup.le_topologicalClosure _ (tuple_word_mem d U t w)⟩

omit [Fintype I] [∀ i,Fintype (A i)] [∀ i,CompactSpace (G i)]
  [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] in
theorem subgroupDelay_mul (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (i : I) (x y : clockSubgroup d U) :
    subgroupDelay d U i (x*y)=subgroupDelay d U i x+subgroupDelay d U i y := rfl

omit [∀ i,Fintype (A i)] [∀ i,CompactSpace (G i)]
  [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] in
theorem liftWord_delay (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (t : ℝ) (w : ∀ i,List (A i)) (i : I) :
    subgroupDelay d U i (liftWord d U t w)=duration (d i) (w i)-t := by
  change wordDelay d i (w i)-t=duration (d i) (w i)-t
  rfl

omit [∀ i,Fintype (A i)] [∀ i,CompactSpace (G i)]
  [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] in
theorem liftReverseWord_delay (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (t : ℝ) (w : ∀ i,List (A i)) (i : I) :
    subgroupDelay d U i (liftWord d U t (fun j=>(w j).reverse))=duration (d i) (w i)-t := by
  rw [liftWord_delay, duration, List.map_reverse, (List.reverse_perm _).sum_eq]
  rfl

theorem normalized_word_transports_stationary
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (m : Measure (clockSubgroup d U)) [m.IsMulRightInvariant] [MeasurableMul (clockSubgroup d U)]
    [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (p : ∀ i,A i→ℝ) (hp : ∀ i j,0≤p i j) (hs : ∀ i,∑ j,p i j=1)
    (R : I→ℝ) (hUpper : ∀ i j,d i j≤R i) {ε : ℝ} (hε : 0<ε)
    (hLower : ∀ i j,ε≤d i j) (n : I→ℕ) {t : ℝ} (ht : 0≤t)
    (hBound : ∀ i,t<(n i+1:ℝ)*ε) :
    let m' := m.withDensity (jointDensity p d (subgroupDelay d U))
    let c := (m' univ)⁻¹
    IsProbabilityMeasure (c • m') ∧
    (∑ w : (∀ i,ClockWords (A i) (n i+1)),
      Measure.map (MeasurableEquiv.mulRight (liftWord d U t (fun i=>(decode (w i)).reverse)))
        (c • m.withDensity (fun x=>∏ i,prefixDensity (p i) (d i) t (decode (w i))
          (subgroupDelay d U i x)))) = c • m' := by
  intro m' c
  have hMass := clockSubgroup_density_finite_positive d U m p hp hs R hUpper hε hLower
  refine ⟨normalizedLaw_probability hMass.1 hMass.2,?_⟩
  have hDelay (i : I) : Measurable (subgroupDelay d U i) :=
    ((continuous_delay i).comp continuous_subtype_val).measurable
  have e := right_invariant_clock_stationary m (subgroupDelay d U) hDelay
    (subgroupDelay_mul d U) p d hp hs (fun _=>ε) (fun _=>hε.le) hLower n (fun _=>t) (fun _=>ht)
    hBound (fun w=>liftWord d U t (fun i=>(decode (w i)).reverse)) (fun w i=>liftReverseWord_delay d U t _ i)
  simp_rw [Measure.map_smul]
  rw [← Finset.smul_sum,e]
  rfl

#print axioms liftReverseWord_delay
#print axioms normalized_word_transports_stationary
end ConditionalPowers.ClockHaarStationary
