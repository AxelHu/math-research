import ConditionalPowers.TransferStops
import ConditionalPowers.StoppedAffineProduct
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset
open scoped Classical
namespace ConditionalPowers.RealStopTree
variable {X : Type*} [MeasurableSpace X] {V : ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]
def weight (μ : Measure X) (W : ∀ n,X→V n) (n : ℕ) (i : V n) := μ.real (W n ⁻¹' {i})

/-- True masses of a stopping tower sum over the children with the
prescribed parent. Each level can have a different finite word horizon. -/
theorem fiber_sum (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n)
    (hp : ∀ n x,par n (W (n+1) x)=W n x) (n : ℕ) (i : V n) :
    (∑ j with par n j=i,weight μ W (n+1) j)=weight μ W n i := by
  classical
  let Z := univ.filter (fun j=>par n j=i)
  have h := sum_measureReal_preimage_singleton (μ:=μ) (f:=W (n+1)) Z
    (fun j _=>hw _ (measurableSet_singleton j))
  have hset : W (n+1) ⁻¹' (↑Z : Set (V (n+1)))=W n ⁻¹' {i} := by
    ext x
    simp [Z,hp n x]
  simpa only [weight,hset,Z] using h

abbrev Live (μ : Measure X) (W : ∀ n,X→V n) (n : ℕ) := {i : V n // 0<weight μ W n i}

theorem live_parent (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n)
    (hp : ∀ n x,par n (W (n+1) x)=W n x) (n : ℕ) (j : Live μ W (n+1)) :
    0<weight μ W n (par n j.val) := by
  classical
  rw [← fiber_sum μ W hw par hp]
  apply j.2.trans_le
  exact single_le_sum (f:=fun k:V (n+1)=>weight μ W (n+1) k) (fun _ _=>measureReal_nonneg)
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)

/-- On true positive-mass histories there are no dummy transition rows.
The finite row is literally the normalized child mass. -/
def prob (μ : Measure X) (W : ∀ n,X→V n)
    (par : ∀ n,V (n+1)→V n) (n : ℕ) (i : Live μ W n) (j : Live μ W (n+1)) :=
  if par n j.val=i.val then weight μ W (n+1) j.val/weight μ W n i.val else 0

theorem normalized (μ : Measure X) [IsFiniteMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n)
    (hp : ∀ n x,par n (W (n+1) x)=W n x) (n : ℕ) (i : Live μ W n) :
    ∑ j,prob μ W par n i j=1 := by
  classical
  let f := fun j:V (n+1)=>if par n j=i.val then weight μ W (n+1) j else 0
  have hsum : ∑ j,f j=weight μ W n i.val := by
    simpa only [f,←sum_filter] using fiber_sum μ W hw par hp n i.val
  have hzero (j : V (n+1)) (hz : ¬0<weight μ W (n+1) j) : f j=0 := by
    have h0 : weight μ W (n+1) j=0 := le_antisymm (not_lt.mp hz) measureReal_nonneg
    simp [f,h0]
  have hlive : ∑ j:Live μ W (n+1), f j.val=weight μ W n i.val := by
    let Z := univ.filter (fun j:V (n+1)=>0<weight μ W (n+1) j)
    rw [←hsum,← Finset.sum_subtype Z (fun j=>by simp [Z]) f]
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact hzero _ (fun h=>hj (mem_filter.mpr ⟨mem_univ _,h⟩))
  calc
    _ = ∑ j:Live μ W (n+1),f j.val/weight μ W n i.val := by
      apply sum_congr rfl
      intro j _
      by_cases h : par n j.val=i.val <;> simp [prob,f,h]
    _ = _ := by rw [←sum_div,hlive,div_self i.2.ne']

section Stops
open OrdinaryStop TransferStops
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]

/-- The nodes on which the entropy proof runs are the positive original
ordinary cylinder events. The child-parent identity is pointwise on every
address, even for unequal contractions and unequal factor horizons. -/
theorem ordinary (d : ∀ i,A i→ℝ) (t : ℕ→I→ℝ) (ht : ∀ n i,t n i≤t (n+1) i)
    (N : ℕ→I→ℕ) (hN : ∀ n i x,t n i≤elapsed (d i) x (N n i)) (pad : ∀ i,A i) :
    let W := fun n=>read d (t n) (N n) (hN n) pad
    ∃ par : ∀ n,Words A (N (n+1))→Words A (N n), (∀ n x,par n (W (n+1) x)=W n x) ∧
      ∀ (μ : Measure (Addr A)) [IsFiniteMeasure μ] (n : ℕ) (i : Live μ W n),
        ∑ j,prob μ W par n i j=1 := by
  classical
  intro W
  choose par hpar using fun n=>factors d (t n) (t (n+1)) (ht n) (N n) (N (n+1)) (hN n) (hN (n+1)) pad
  refine ⟨par,hpar,?_⟩
  intro μ hμ n i
  exact normalized μ W (fun _=>measurable_read _ _ _ _ _) par hpar n i
end Stops
#print axioms ordinary
end ConditionalPowers.RealStopTree
