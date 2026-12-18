import ProductFibres.ImplicitPinCharts
import Mathlib.Tactic

/-! Actual differences of pin observations. The Jacobian in the eliminated
pin coordinates consists of the corresponding differences of norm derivatives.
For variable leaf planes the anchor terms depend on the exceptional parameter,
but contribute nothing to that partial derivative. -/
noncomputable section
namespace ProductFibres.PinEquationJacobian
open MeasureTheory Set Filter Topology ImplicitPinCharts
open scoped NNReal
variable {X E Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k n : ℕ}

def baseProjection : (Free X k × E) →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ X (Fin k→ℝ)).comp (ContinuousLinearMap.fst ℝ (Free X k) E)

def pinEquations (N : Y→ℝ) (a b : Fin n→X→Y) (P : Free X k × E→L[ℝ] Y)
    (q : Free X k × E) (i : Fin n) : ℝ :=
  N (a i q.1.1-P q)-N (b i q.1.1-P q)

def fullJacobian (A B : Fin n→X→L[ℝ] Y) (U V : Fin n→Y→L[ℝ] ℝ)
    (P : Free X k × E→L[ℝ] Y) : Free X k × E→L[ℝ] (Fin n→ℝ) :=
  ContinuousLinearMap.pi fun i => (U i).comp ((A i).comp baseProjection-P)-
    (V i).comp ((B i).comp baseProjection-P)

def partialJacobian (U V : Fin n→Y→L[ℝ] ℝ)
    (P : Free X k × E→L[ℝ] Y) : E→L[ℝ] (Fin n→ℝ) :=
  ContinuousLinearMap.pi fun i => (V i-U i).comp (P.comp (ContinuousLinearMap.inr ℝ (Free X k) E))

theorem differentiated_pinEquations
    (N : Y→ℝ) (a b : Fin n→X→Y) (P : Free X k × E→L[ℝ] Y)
    (q : Free X k × E) (A B : Fin n→X→L[ℝ] Y) (U V : Fin n→Y→L[ℝ] ℝ)
    (ha : ∀ i,HasStrictFDerivAt (a i) (A i) q.1.1)
    (hb : ∀ i,HasStrictFDerivAt (b i) (B i) q.1.1)
    (hU : ∀ i,HasStrictFDerivAt N (U i) (a i q.1.1-P q))
    (hV : ∀ i,HasStrictFDerivAt N (V i) (b i q.1.1-P q)) :
    HasStrictFDerivAt (pinEquations N a b P) (fullJacobian A B U V P) q := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  have ha' := (ha i).comp q (baseProjection (X:=X) (E:=E) (k:=k)).hasStrictFDerivAt
  have hb' := (hb i).comp q (baseProjection (X:=X) (E:=E) (k:=k)).hasStrictFDerivAt
  exact ((hU i).comp q (ha'.sub P.hasStrictFDerivAt)).sub
    ((hV i).comp q (hb'.sub P.hasStrictFDerivAt))

theorem fullJacobian_eliminated (A B : Fin n→X→L[ℝ] Y) (U V : Fin n→Y→L[ℝ] ℝ)
    (P : Free X k × E→L[ℝ] Y) :
    (fullJacobian A B U V P).comp (ContinuousLinearMap.inr ℝ (Free X k) E)=
      partialJacobian U V P := by
  ext d i
  change (U i) ((A i) 0-P (0,d))-(V i) ((B i) 0-P (0,d))=
    (V i-U i) (P (0,d))
  simp only [map_zero,zero_sub,map_neg,ContinuousLinearMap.sub_apply]
  ring

variable [CompleteSpace X] [CompleteSpace E] [SecondCountableTopology X] [SecondCountableTopology E]
  [MeasurableSpace X] [BorelSpace X]

theorem dimH_pin_centres_from_jacobians
    (N : Y→ℝ) (a b : Fin n→X→Y) (P : Free X k × E→L[ℝ] Y)
    (s : Set X) (hs : dimH s=0) (T : Set (Free X k × E))
    (hBase : ∀ q∈T,q.1.1∈s) (hEq : ∀ q∈T,pinEquations N a b P q=0)
    (hDiff : ∀ q∈T,∃ (A B : Fin n→X→L[ℝ] Y) (U V : Fin n→Y→L[ℝ] ℝ),
      (∀ i,HasStrictFDerivAt (a i) (A i) q.1.1) ∧
      (∀ i,HasStrictFDerivAt (b i) (B i) q.1.1) ∧
      (∀ i,HasStrictFDerivAt N (U i) (a i q.1.1-P q)) ∧
      (∀ i,HasStrictFDerivAt N (V i) (b i q.1.1-P q)) ∧
      (partialJacobian U V P).IsInvertible) :
    dimH (P '' T)≤k := by
  apply dimH_regular_zero_image (pinEquations N a b P) s hs T hBase hEq _ _ P.lipschitz
  intro q hq
  obtain ⟨A,B,U,V,ha,hb,hU,hV,hInv⟩ := hDiff q hq
  exact ⟨fullJacobian A B U V P,differentiated_pinEquations N a b P q A B U V ha hb hU hV,
    (fullJacobian_eliminated A B U V P).symm ▸ hInv⟩

#print axioms differentiated_pinEquations
#print axioms fullJacobian_eliminated
#print axioms dimH_pin_centres_from_jacobians

/-- Assemble the two types of external-pin charts: a fixed test plane is
represented by a singleton parameter set, and a moving test plane by its
zero-dimensional parameter set. A countable family of anchor tuples does
not change the dimension bound. -/
theorem dimH_countable_pin_families {ι : Type*} [Countable ι]
    (N : Y→ℝ) (a b : ι→Fin n→X→Y) (P : ι→(Free X k × E→L[ℝ] Y))
    (s : ι→Set X) (hs : ∀ j,dimH (s j)=0)
    (T : ι→Set (Free X k × E)) (pins : Set Y)
    (hCover : pins⊆⋃ j,P j '' T j)
    (hBase : ∀ j,∀ q∈T j,q.1.1∈s j)
    (hEq : ∀ j,∀ q∈T j,pinEquations N (a j) (b j) (P j) q=0)
    (hDiff : ∀ j,∀ q∈T j,∃ (A B : Fin n→X→L[ℝ] Y) (U V : Fin n→Y→L[ℝ] ℝ),
      (∀ i,HasStrictFDerivAt (a j i) (A i) q.1.1) ∧
      (∀ i,HasStrictFDerivAt (b j i) (B i) q.1.1) ∧
      (∀ i,HasStrictFDerivAt N (U i) (a j i q.1.1-P j q)) ∧
      (∀ i,HasStrictFDerivAt N (V i) (b j i q.1.1-P j q)) ∧
      (partialJacobian U V (P j)).IsInvertible) :
    dimH pins≤k := by
  refine (dimH_mono hCover).trans ?_
  rw [dimH_iUnion]
  exact iSup_le (fun j=>dimH_pin_centres_from_jacobians N (a j) (b j) (P j)
    (s j) (hs j) (T j) (hBase j) (hEq j) (hDiff j))

#print axioms dimH_countable_pin_families

end ProductFibres.PinEquationJacobian
