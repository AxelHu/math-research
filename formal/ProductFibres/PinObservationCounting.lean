import ProductFibres.PinCoordinateCharts
import ProductFibres.FlatLeafDenseWitness
import Mathlib.Tactic

/-! Fixed or moving leaf planes: the witnesses are indexed by a countable
observation family and finitely many pivot choices. The bad-pin set furnished
with these actual witnesses is contained in countably many pin charts. -/
noncomputable section
namespace ProductFibres.PinObservationCounting
open Set Module MeasureTheory PinEquationJacobian ImplicitPinCharts CoordinateNormalRank
  PinCoordinateCharts
open scoped NNReal
variable {T V : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [SecondCountableTopology T]
    [MeasurableSpace T] [BorelSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι I : Type*} [Finite ι] [Countable I] {k : ℕ}

def IsRegularObservation (N : V→ℝ) (a b : Fin k→T→V)
    (J : (Fin k→ℝ)→L[ℝ] V) (t : T) (c : V) : Prop :=
    (∀ i,N (a i t-c)=N (b i t-c)) ∧
    ∃ (A B : Fin k→T→L[ℝ] V) (U W : Fin k→V→L[ℝ] ℝ),
      (∀ i,HasStrictFDerivAt (a i) (A i) t) ∧
      (∀ i,HasStrictFDerivAt (b i) (B i) t) ∧
      (∀ i,HasStrictFDerivAt N (U i) (a i t-c)) ∧
      (∀ i,HasStrictFDerivAt N (W i) (b i t-c)) ∧
      ((ContinuousLinearMap.pi (fun i=>W i-U i)).comp J).IsInvertible

theorem dimH_of_countable_regular_observations
    (N : V→ℝ) (a b : I→Fin k→T→V) (basis : Basis ι ℝ V)
    (S : I→Set T) (hS : ∀ i,dimH (S i)=0) (pins : Set V)
    (hCover : ∀ c∈pins,∃ i t j,t∈S i ∧
      IsRegularObservation N (a i) (b i) (coordinateDirections basis j) t c) :
    dimH pins≤((finrank ℝ V-k : ℕ) : ENNReal) := by
  classical
  let Good := {j : Fin k→ι | Function.Injective (coordinateDirections basis j)}
  let J (j : Good) := coordinateDirections basis j.1
  choose e he using fun j : Good=>exists_global_pin_chart (J j) j.2
  let P (z : I×Good) : Free T (finrank ℝ V-k) × (Fin k→ℝ)→L[ℝ] V := pinReadout (e z.2)
  let Z (z : I×Good) : Set (Free T (finrank ℝ V-k) × (Fin k→ℝ)) :=
    {x | x.1.1∈S z.1 ∧ IsRegularObservation N (a z.1) (b z.1) (J z.2) x.1.1 (P z x)}
  letI : Countable Good := inferInstance
  refine dimH_countable_pin_families N (a ∘ Prod.fst) (b ∘ Prod.fst) P
    (S ∘ Prod.fst) (fun z=>hS z.1) Z pins ?_ (fun _ _ hx=>hx.1) ?_ ?_
  · intro c hc
    obtain ⟨i,t,j,ht,hObs⟩ := hCover c hc
    obtain ⟨A,B,U,W,_,_,_,_,hInv⟩ := hObs.2
    let j' : Good := ⟨j,directions_injective_of_partial_invertible _ _ hInv⟩
    let q := (e j').symm c
    let x : Free T (finrank ℝ V-k) × (Fin k→ℝ) := ((t,q.1),q.2)
    have hx : P (i,j') x=c := (e j').apply_symm_apply c
    refine mem_iUnion.mpr ⟨(i,j'),x,⟨ht,?_⟩,hx⟩
    change IsRegularObservation N (a i) (b i) (J j') t (P (i,j') x)
    rwa [hx]
  · intro z x hx
    ext i
    exact sub_eq_zero.mpr (hx.2.1 i)
  · intro z x hx
    obtain ⟨A,B,U,W,ha,hb,hdu,hdw,hInv⟩ := hx.2.2
    refine ⟨A,B,U,W,ha,hb,hdu,hdw,?_⟩
    rw [show P z=pinReadout (e z.2) from rfl,pinReadout_partial _ _ (he z.2)]
    exact hInv

#print axioms dimH_of_countable_regular_observations
end ProductFibres.PinObservationCounting
