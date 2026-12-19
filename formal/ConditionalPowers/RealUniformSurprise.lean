import ConditionalPowers.FixedFreshAtoms
import ConditionalPowers.UniformFreshHorizon
import ConditionalPowers.FreshTransitionRow
import ConditionalPowers.LabelSurprise
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset Real
open scoped Classical
namespace ConditionalPowers.RealUniformSurprise
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]

/-- A strictly positive lower bound for all nonzero edges at fixed
block duration, chosen before the past, absolute time, enumerating
horizons and labels. Zero-probability letters cause no problem. -/
theorem row_floor (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) {b : ℝ} (hb : 0<b) (hd : ∀ i a,b≤d i a) (l : ℝ) (pad : ∀ i,A i) :
    let μ := addressLaw p
    ∃ a : ℝ,0<a ∧ a≤1 ∧ ∀ (t : ℕ→I→ℝ) (_ : ∀ n i,t (n+1) i≤t n i+l)
      (N : ℕ→I→ℕ) (hN : ∀ n i x,t n i≤elapsed (d i) x (N n i)),
      let W := fun n=>read d (t n) (N n) (hN n) pad
      ∀ (par : ∀ n,Words A (N (n+1))→Words A (N n)) (_ : ∀ n x,par n (W (n+1) x)=W n x)
        (n : ℕ) (i : Live μ W n) (j : Live μ W (n+1)),
        prob μ W par n i j≠0 → a≤prob μ W par n i j := by
  classical
  intro μ
  let H := ⌈l/b⌉₊
  let r := UniformFreshHorizon.raw (A:=A) H
  obtain ⟨a,ha,ha1,hA⟩ := FixedFreshAtoms.lower_bound μ r (UniformFreshHorizon.measurable_raw H)
  refine ⟨a,ha,ha1,?_⟩
  intro t ht N hN W par hpar n i j he
  obtain ⟨z,hz,hrow⟩ := FreshTransitionRow.row p d t N hN pad par hpar n i
  obtain ⟨f,hf⟩ := UniformFreshHorizon.factor d hb hd (t n) (t (n+1)) l (ht n) (N n) (N (n+1)) (hN n) (hN (n+1)) pad z
  change ∀ x,W (n+1) (prepend (fun a=>(W n z a).1.val) z x)=f (r x) at hf
  change W n z=i.val at hz
  change ∀ j:Live μ W (n+1), prob μ W par n i j=μ.real ((W (n+1) ∘ prepend (fun a=>(i.val a).1.val) z) ⁻¹' {j.val}) at hrow
  rw [hz] at hf
  have hset : ((W (n+1) ∘ prepend (fun a=>(i.val a).1.val) z) ⁻¹' {j.val})=r ⁻¹' (f ⁻¹' {j.val}) := by
    ext x
    change W (n+1) (prepend (fun a=>(i.val a).1.val) z x)=j.val ↔ f (r x)=j.val
    rw [hf]
  rw [hrow j,hset] at he ⊢
  exact hA _ (lt_of_le_of_ne measureReal_nonneg (Ne.symm he))

/-- A uniform floor on positive child probabilities also bounds centered
conditional LABEL surprises. No lower bound on unrealized labels is used. -/
theorem label_deviation {S J : Type*} [Fintype S] [DecidableEq J] (k : S→ℝ)
    (hk : ∀ j,0≤k j) (h1 : ∑ j,k j=1) (lab : S→J) {a : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hf : ∀ j,k j≠0 → a≤k j) :
    let q := fun y=>∑ j,if lab j=y then k j else 0
    let L := fun j=> -log (q (lab j))
    let m := ∑ j,k j*L j
    ∀ j,k j≠0 → |m-L j|≤ -log a := by
  classical
  intro q L m
  have bnd (j:S) (_:k j≠0) : 0≤L j ∧ L j≤ -log a :=
    LabelSurprise.label_surprise_bounded k lab hk h1 ha ha1 hf (lab j)
  have hm0 : 0≤m := sum_nonneg (fun j _=>by
    by_cases h:k j=0
    · simp [h]
    · exact mul_nonneg (hk j) (bnd j h).1)
  have hm : m≤ -log a := by
    calc
      m ≤ ∑ j,k j*(-log a) := sum_le_sum (fun j _=>by
        by_cases h:k j=0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (bnd j h).2 (hk j))
      _ = _ := by rw [←sum_mul,h1,one_mul]
  intro j hj
  obtain ⟨hlo,hhi⟩ := bnd j hj
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms row_floor
#print axioms label_deviation
end ConditionalPowers.RealUniformSurprise
