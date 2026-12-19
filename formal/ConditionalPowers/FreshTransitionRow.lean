import ConditionalPowers.RealSimultaneousHistory
import ConditionalPowers.BernoulliPrepend
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset
open scoped Classical ENNReal
namespace ConditionalPowers.FreshTransitionRow
open BernoulliPrepend TransferStops OrdinaryStop RealStopTree
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]

/-- A child observable tested under the true conditional law of a positive
stopped parent is exactly the corresponding observable of a fresh address
with the realized prefix prepended. This is an identity of real masses,
not an assumed expectation or an independence approximation. -/
theorem test (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (t : I→ℝ) (N : I→ℕ) (hN : ∀ i x,t i≤elapsed (d i) x (N i)) (pad : ∀ i,A i)
    (z : Addr A) (D : Set (Addr A)) (hD : MeasurableSet D) :
    let μ := addressLaw p
    let W := read d t N hN pad
    let C := W ⁻¹' {W z}
    let k := fun i=>(W z i).1.val
    0<μ.real C → μ.real (D∩C)/μ.real C=μ.real (prepend k z ⁻¹' D) := by
  intro μ W C k hpos
  have hs : μ.restrict C= μ C • μ.map (prepend k z) := stopped_law p d t N hN pad z
  have eq := congrArg (fun ν : Measure (Addr A)=>ν D) hs
  change μ.restrict C D=(μ C • μ.map (prepend k z)) D at eq
  rw [Measure.restrict_apply hD,Measure.smul_apply,smul_eq_mul,Measure.map_apply (measurable_prepend k z) hD] at eq
  have hr := congrArg ENNReal.toReal eq
  rw [ENNReal.toReal_mul] at hr
  apply (div_eq_iff hpos.ne').mpr
  exact hr.trans (mul_comm _ _)

/-- The transition probability on the live tree is the true Bernoulli
law of the next stopped word obtained from the independent fresh input.
This includes every candidate child, also those of a different parent. -/
theorem row (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (t : ℕ→I→ℝ) (N : ℕ→I→ℕ) (hN : ∀ n i x,t n i≤elapsed (d i) x (N n i))
    (pad : ∀ i,A i) :
    let μ := addressLaw p
    let W := fun n=>read d (t n) (N n) (hN n) pad
    ∀ (par : ∀ n,Words A (N (n+1))→Words A (N n)) (_ : ∀ n x,par n (W (n+1) x)=W n x)
      (n : ℕ) (i : Live μ W n),∃ z : Addr A,W n z=i.val ∧
        ∀ j : Live μ W (n+1),prob μ W par n i j =
          μ.real ((W (n+1) ∘ prepend (fun a=>(i.val a).1.val) z) ⁻¹' {j.val}) := by
  classical
  intro μ W par hpar n i
  have hn : (W n ⁻¹' {i.val}).Nonempty := by
    by_contra he
    have hh := i.2
    simp [weight,not_nonempty_iff_eq_empty.mp he] at hh
  obtain ⟨z,hz⟩ := hn
  have hz' : W n z=i.val := hz
  refine ⟨z,hz',?_⟩
  intro j
  let D := W (n+1) ⁻¹' {j.val}
  let C := W n ⁻¹' {i.val}
  have hD : MeasurableSet D := (measurable_read _ _ _ _ _) (measurableSet_singleton _)
  have HH := test p d (t n) (N n) (hN n) pad z D hD
  change 0<μ.real (W n ⁻¹' {W n z}) → μ.real (D∩(W n ⁻¹' {W n z}))/μ.real (W n ⁻¹' {W n z})=
    μ.real (prepend (fun a=>(W n z a).1.val) z ⁻¹' D) at HH
  rw [hz'] at HH
  specialize HH i.2
  change μ.real (D∩C)/μ.real C=μ.real ((W (n+1) ∘ prepend (fun a=>(i.val a).1.val) z) ⁻¹' {j.val}) at HH
  unfold prob
  by_cases h : par n j.val=i.val
  · have hs : D⊆C := by
      intro a ha
      change W n a=i.val
      change W (n+1) a=j.val at ha
      rw [←hpar n a,ha,h]
    rw [if_pos h]
    simpa only [inter_eq_left.mpr hs] using HH
  · have hem : D∩C=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ⟨ha,hb⟩
      change W (n+1) a=j.val at ha
      change W n a=i.val at hb
      exact h (ha ▸ (hpar n a).trans hb)
    rw [if_neg h]
    simpa only [hem,measureReal_empty,zero_div] using HH
#print axioms row
end ConditionalPowers.FreshTransitionRow
