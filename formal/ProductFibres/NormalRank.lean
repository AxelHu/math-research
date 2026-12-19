import ProductFibres.PinEquationJacobian
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! Independent row functionals really do supply eliminated pin directions:
the map of their joint evaluations is onto, and has a continuous linear
right inverse. -/
noncomputable section
namespace ProductFibres.NormalRank
open Set Function Finset ContinuousLinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem pi_surjective_of_independent (w : Fin n→V→L[ℝ] ℝ)
    (hw : LinearIndependent ℝ w) :
    Function.Surjective (ContinuousLinearMap.pi w) := by
  classical
  let A : V →ₗ[ℝ] (Fin n→ℝ) := (ContinuousLinearMap.pi w).toLinearMap
  change Function.Surjective A
  apply LinearMap.dualMap_injective_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  let b := Pi.basisFun ℝ (Fin n)
  have hSum : (∑ i, (u (b i)) • w i)=0 := by
    ext x
    have hx : u (A x)=0 := congrArg (fun z : Module.Dual ℝ V=>z x) hu
    have hL : ∑ i,b.repr (A x) i • b i=A x := b.sum_repr (A x)
    have H := congrArg (fun y=>u y) hL
    change u (∑ i,b.repr (A x) i • b i)=u (A x) at H
    rw [map_sum] at H
    simp only [map_smul,smul_eq_mul,b,Pi.basisFun_repr] at H
    rw [hx] at H
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      ContinuousLinearMap.zero_apply]
    exact (Finset.sum_congr rfl (fun i _=>mul_comm (u (b i)) (w i x))).trans H
  have hCoeff := (linearIndependent_iff'.mp hw) Finset.univ (fun i=>u (b i)) hSum
  apply b.ext
  intro i
  exact hCoeff i (Finset.mem_univ _)

theorem eliminated_directions (w : Fin n→V→L[ℝ] ℝ) (hw : LinearIndependent ℝ w) :
    ∃ J : (Fin n→ℝ)→L[ℝ] V,
      (ContinuousLinearMap.pi w).comp J=ContinuousLinearMap.id ℝ (Fin n→ℝ) := by
  obtain ⟨J,hJ⟩ := HasRightInverse.of_surjective_of_finiteDimensional
    (f:=ContinuousLinearMap.pi w) (pi_surjective_of_independent w hw)
  exact ⟨J,ContinuousLinearMap.ext hJ⟩

#print axioms pi_surjective_of_independent
#print axioms eliminated_directions

/-- An affine normal family with sufficient direction rank yields actual anchor
points and actual pin directions whose derivative matrix is the identity. -/
theorem select_independent_differences {ι : Type*} [FiniteDimensional ℝ V]
    (normal : ι→V→L[ℝ] ℝ) (i0 : ι)
    (hDim : n≤Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i=>normal i-normal i0)))) :
    ∃ (indices : Fin n→ι) (J : (Fin n→ℝ)→L[ℝ] V),
      LinearIndependent ℝ (fun j=>normal (indices j)-normal i0) ∧
      (ContinuousLinearMap.pi (fun j=>normal (indices j)-normal i0)).comp J =
        ContinuousLinearMap.id ℝ (Fin n→ℝ) := by
  classical
  let s := Set.range (fun i=>normal i-normal i0)
  obtain ⟨w,hw,_,hW⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  let e := Fin.castLEEmb hDim
  have hIn (j : Fin n) : w (e j)∈s := hw _
  choose idx hIdx using hIn
  have he : (fun j=>normal (idx j)-normal i0)=w ∘ e := funext hIdx
  have hLI : LinearIndependent ℝ (fun j=>normal (idx j)-normal i0) := by
    rw [he]
    exact hW.comp e e.injective
  obtain ⟨J,hJ⟩ := eliminated_directions _ hLI
  exact ⟨idx,J,hLI,hJ⟩

#print axioms select_independent_differences


section DenseAnchors
open Topology
variable {A : Type*} [TopologicalSpace A]

def normalMatrix (normal : A→V→L[ℝ] ℝ) (J : (Fin n→ℝ)→L[ℝ] V)
    (q : (Fin n→A) × A) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>(normal (q.1 i)-normal q.2) (J (Pi.single j 1))

theorem normalMatrix_continuous (normal : A→V→L[ℝ] ℝ) (hC : Continuous normal)
    (J : (Fin n→ℝ)→L[ℝ] V) :
    Continuous fun q : (Fin n→A) × A => (normalMatrix normal J q).det := by
  have hEntry (i j : Fin n) : Continuous (fun q : (Fin n→A) × A=>normalMatrix normal J q i j) := by
    change Continuous (fun q : (Fin n→A) × A=>
      normal (q.1 i) (J (Pi.single j 1))-normal q.2 (J (Pi.single j 1)))
    fun_prop
  simp only [Matrix.det_apply]
  fun_prop

theorem dense_anchors_preserve_nonsingular
    (normal : A→V→L[ℝ] ℝ) (hC : Continuous normal)
    (J : (Fin n→ℝ)→L[ℝ] V) (openAnchors denseAnchors : Set A)
    (hOpen : IsOpen openAnchors) (hDense : Dense denseAnchors)
    (given : (Fin n→A) × A) (hEach : ∀ i,given.1 i∈openAnchors)
    (hAnchor : given.2∈openAnchors) (hDet : (normalMatrix normal J given).det≠0) :
    ∃ q : (Fin n→A) × A,
      (∀ i,q.1 i∈openAnchors ∩ denseAnchors) ∧ q.2∈openAnchors ∩ denseAnchors ∧
      (normalMatrix normal J q).det≠0 := by
  let U : Set ((Fin n→A) × A) :=
    (Set.pi univ (fun _=>openAnchors) ×ˢ openAnchors) ∩ {q | (normalMatrix normal J q).det≠0}
  have hU : IsOpen U :=
    ((isOpen_set_pi finite_univ fun _ _=>hOpen).prod hOpen).inter
      (isOpen_ne_fun (normalMatrix_continuous normal hC J) continuous_const)
  have hUg : given∈U := ⟨⟨Set.mem_univ_pi.mpr hEach,hAnchor⟩,hDet⟩
  have hD : Dense (Set.pi univ (fun _ : Fin n=>denseAnchors) ×ˢ denseAnchors) :=
    (dense_pi univ (fun _ _=>hDense)).prod hDense
  obtain ⟨q,hq,hd⟩ := hD.inter_open_nonempty _ hU ⟨given,hUg⟩
  exact ⟨q,fun i=>⟨Set.mem_univ_pi.mp hq.1.1 i,Set.mem_univ_pi.mp hd.1 i⟩,
    ⟨hq.1.2,hd.2⟩,hq.2⟩


def normalJacobian (normal : A→V→L[ℝ] ℝ) (J : (Fin n→ℝ)→L[ℝ] V)
    (q : (Fin n→A) × A) : (Fin n→ℝ)→L[ℝ] (Fin n→ℝ) :=
  (ContinuousLinearMap.pi (fun i=>normal (q.1 i)-normal q.2)).comp J

omit [TopologicalSpace A] in
theorem matrix_is_normalJacobian (normal : A→V→L[ℝ] ℝ) (J : (Fin n→ℝ)→L[ℝ] V)
    (q : (Fin n→A) × A) :
    LinearMap.toMatrix (Pi.basisFun ℝ _) (Pi.basisFun ℝ _) (normalJacobian normal J q).toLinearMap =
      normalMatrix normal J q := by
  ext i j
  rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
  rfl

omit [TopologicalSpace A] in
theorem normalJacobian_invertible (normal : A→V→L[ℝ] ℝ) (J : (Fin n→ℝ)→L[ℝ] V)
    (q : (Fin n→A) × A) (h : (normalMatrix normal J q).det≠0) :
    (normalJacobian normal J q).IsInvertible := by
  have hUnit : IsUnit (normalJacobian normal J q).toLinearMap.det := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ _),matrix_is_normalJacobian]
    exact isUnit_iff_ne_zero.mpr h
  refine ⟨(LinearMap.equivOfIsUnitDet hUnit).toContinuousLinearEquiv,?_⟩
  ext x i
  change (LinearMap.equivOfIsUnitDet hUnit x) i=(normalJacobian normal J q x) i
  rw [LinearMap.equivOfIsUnitDet_apply]
  rfl

omit [TopologicalSpace A] in
theorem normalMatrix_eq_one (normal : A→V→L[ℝ] ℝ) (J : (Fin n→ℝ)→L[ℝ] V)
    (q : (Fin n→A) × A)
    (h : normalJacobian normal J q=ContinuousLinearMap.id ℝ (Fin n→ℝ)) :
    normalMatrix normal J q=1 := by
  rw [←matrix_is_normalJacobian,h]
  simp

theorem dense_anchors_from_normal_rank [FiniteDimensional ℝ V]
    (normal : A→V→L[ℝ] ℝ) (hC : Continuous normal)
    (openAnchors denseAnchors : Set A) (hOpen : IsOpen openAnchors)
    (hDense : Dense denseAnchors) (q0 : openAnchors)
    (hDim : n≤Module.finrank ℝ (Submodule.span ℝ
      (Set.range (fun i : openAnchors=>normal i-normal q0)))) :
    ∃ (J : (Fin n→ℝ)→L[ℝ] V) (q : (Fin n→A) × A),
      (∀ i,q.1 i∈openAnchors ∩ denseAnchors) ∧ q.2∈openAnchors ∩ denseAnchors ∧
      (normalJacobian normal J q).IsInvertible := by
  obtain ⟨indices,J,_,hJ⟩ := select_independent_differences (fun i : openAnchors=>normal i) q0 hDim
  let given : (Fin n→A) × A := (fun j=>indices j,q0)
  have hMat := normalMatrix_eq_one normal J given hJ
  obtain ⟨q,hq,hq0,hD⟩ := dense_anchors_preserve_nonsingular normal hC J openAnchors denseAnchors
    hOpen hDense given (fun i=>(indices i).2) q0.2 (by rw [hMat,Matrix.det_one]; exact one_ne_zero)
  exact ⟨J,q,hq,hq0,normalJacobian_invertible normal J q hD⟩

#print axioms dense_anchors_from_normal_rank

end DenseAnchors

#print axioms dense_anchors_preserve_nonsingular

end ProductFibres.NormalRank
