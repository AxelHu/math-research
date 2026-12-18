import ConditionalPowers.ClockDensityNormalization
import ConditionalPowers.ClockStateLaw
import Mathlib.Tactic

/-! The clock survival law can be normalized on the *actual* closed joint
clock subgroup: all its mass lies over a compact delay box; a genuine
common time shift yields a nonempty relative open box of unit survival
density. No independent-coordinate assumption on the subgroup is used. -/
noncomputable section
namespace ConditionalPowers.ClockHaarMass
open MeasureTheory Measure Set Filter Topology Multiplicative
open ClockDensityNormalization ClockReachable JointClockSemigroup
open scoped ENNReal
variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)]
variable [∀ i,IsTopologicalGroup (G i)] [∀ i,CompactSpace (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

def clockSubgroup (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) : Subgroup (Joint G) :=
  (Subgroup.closure (generators d U)).topologicalClosure

def subgroupDelay (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (i : I) (x : clockSubgroup d U) : ℝ := delay (x:Joint G) i

omit [Fintype I] [∀ i,Fintype (A i)] [MeasurableSpace (Joint G)] [BorelSpace (Joint G)] in
theorem subgroup_box_compact (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (R : I→ℝ) :
    IsCompact (clockBox (subgroupDelay d U) R) := by
  let B (i : I) : Set (Multiplicative ℝ × G i) :=
    (ofAdd '' Icc 0 (R i)) ×ˢ univ
  have hC : IsCompact (Set.univ.pi B) := isCompact_univ_pi (fun i=>(isCompact_Icc.image continuous_ofAdd).prod isCompact_univ)
  have hClosed : IsClosed (clockSubgroup d U : Set (Joint G)) := Subgroup.isClosed_topologicalClosure _
  have hE : clockBox (subgroupDelay d U) R =
      (fun x : clockSubgroup d U=>(x:Joint G)) ⁻¹' Set.univ.pi B := by
    ext x
    change (∀ i,delay (x:Joint G) i∈Icc 0 (R i))↔(x:Joint G)∈Set.univ.pi B
    rw [Set.mem_univ_pi]
    constructor
    · intro h i
      exact ⟨⟨delay (x:Joint G) i,h i,rfl⟩,mem_univ _⟩
    · intro h i
      obtain ⟨⟨v,hv,he⟩,_⟩ := h i
      have he' := congrArg (fun w : Multiplicative ℝ=>toAdd w) he
      change v = delay (x:Joint G) i at he'
      exact he' ▸ hv
  rw [hE]
  exact hClosed.isClosedEmbedding_subtypeVal.isCompact_preimage hC

theorem clockSubgroup_density_finite_positive
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (m : Measure (clockSubgroup d U)) [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure]
    (p : ∀ i,A i→ℝ) (hp : ∀ i j,0≤p i j) (hs : ∀ i,∑ j,p i j=1)
    (R : I→ℝ) (hUpper : ∀ i j,d i j≤R i) {ε : ℝ} (hε : 0<ε)
    (hLower : ∀ i j,ε≤d i j) :
    let m' := m.withDensity (jointDensity p d (subgroupDelay d U))
    0<m' univ ∧ m' univ<∞ := by
  let V : Set (clockSubgroup d U) := ⋂ i,(subgroupDelay d U i) ⁻¹' Ioo (0:ℝ) ε
  have hC (i : I) : Continuous (subgroupDelay d U i) :=
    (continuous_delay i).comp continuous_subtype_val
  have hOpen : IsOpen V := isOpen_iInter_of_finite fun i=>isOpen_Ioo.preimage (hC i)
  have hΓ : commonShift (G:=G) (-ε/2) ∈ clockSubgroup d U :=
    Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (Or.inl (mem_range_self (-ε/2))))
  let x : clockSubgroup d U := ⟨commonShift (G:=G) (-ε/2),hΓ⟩
  have hx : x∈V := by
    change x∈ ⋂ i,(subgroupDelay d U i) ⁻¹' Ioo (0:ℝ) ε
    rw [mem_iInter]
    intro i
    change -(-ε/2)∈Ioo (0:ℝ) ε
    exact ⟨by linarith only [hε],by linarith only [hε]⟩
  refine jointDensity_measure_finite_positive m p d (subgroupDelay d U) hC hp hs R hUpper
    (subgroup_box_compact d U R) V hOpen ⟨x,hx⟩ ?_
  intro q hq i
  have H : subgroupDelay d U i q∈Ioo (0:ℝ) ε := mem_iInter.mp hq i
  exact ⟨H.1.le,fun j=>H.2.trans_le (hLower i j)⟩

def normalizedLaw {X : Type*} [MeasurableSpace X] (m : Measure X) : Measure X := (m univ)⁻¹ • m

theorem normalizedLaw_probability {X : Type*} [MeasurableSpace X] {m : Measure X} (h₀ : 0<m univ) (hFin : m univ < ∞) :
    IsProbabilityMeasure (normalizedLaw m) := by
  constructor
  change (m univ)⁻¹ * m univ=1
  exact ENNReal.inv_mul_cancel h₀.ne' hFin.ne

#print axioms subgroup_box_compact
#print axioms clockSubgroup_density_finite_positive
#print axioms normalizedLaw_probability
end ConditionalPowers.ClockHaarMass
