import ProductFibres.FlatLeafAnchors
import Mathlib.Tactic

/-! Approximate the base point and unprojected directions in a prescribed
dense set, while keeping the points inside the open observation region and
the same fixed coordinate Jacobian nonsingular. -/
noncomputable section
namespace ProductFibres.DenseProjectedPairs
open Set Module Topology NormalRank CoordinateNormalRank FlatLeafAnchors
variable {X V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {k : ℕ}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem det_ne_zero_of_normalJacobian_invertible
    (N : X→V→L[ℝ] ℝ) (J : (Fin k→ℝ)→L[ℝ] V) (q : (Fin k→X) × X)
    (h : (normalJacobian N J q).IsInvertible) : (normalMatrix N J q).det≠0 := by
  obtain ⟨e,he⟩ := h
  rw [←matrix_is_normalJacobian,←he]
  exact isUnit_iff_ne_zero.mp (e.toLinearEquiv.isUnit_det (Pi.basisFun ℝ _) (Pi.basisFun ℝ _))

def projectedTuple (P : X→L[ℝ] X) (q : (Fin k→X) × X) :
    (Fin k→X) × X := (fun i=>q.2+P (q.1 i),q.2)

theorem dense_projected_pairs_preserve_rank
    (N : X→V→L[ℝ] ℝ) (B A : Set X) (hB : IsOpen B) (hA : Dense A)
    (hN : ContinuousOn N B) (P : X→L[ℝ] X) (J : (Fin k→ℝ)→L[ℝ] V)
    (q : X) (y : Fin k→X)
    (hq : q∈B) (hy : ∀ i,y i∈B) (hP : ∀ i,P (y i-q)=y i-q)
    (hRank : (normalJacobian N J (y,q)).IsInvertible) :
    ∃ (a : X) (d : Fin k→X), a∈A ∩ B ∧
      (∀ i,d i∈A ∧ a+P (d i)∈B) ∧
      (normalJacobian N J (projectedTuple P (d,a))).IsInvertible := by
  let T := projectedTuple (k:=k) P
  let U : Set ((Fin k→X) × X) := T ⁻¹' (Set.pi univ (fun _=>B) ×ˢ B)
  have hT : Continuous T := by unfold T projectedTuple; fun_prop
  have hU : IsOpen U := ((isOpen_set_pi finite_univ fun _ _=>hB).prod hB).preimage hT
  let M (t : (Fin k→X) × X) := (normalMatrix N J (T t)).det
  have hUmem (t : (Fin k→X) × X) (ht : t∈U) : (∀ i,t.2+P (t.1 i)∈B) ∧ t.2∈B :=
    ⟨mem_univ_pi.mp ht.1,ht.2⟩
  have hc (i : Fin k) : ContinuousOn (fun t : (Fin k→X) × X=>N (t.2+P (t.1 i))) U :=
    hN.comp (by fun_prop) (fun t ht=>(hUmem t ht).1 i)
  have hc0 : ContinuousOn (fun t : (Fin k→X) × X=>N t.2) U :=
    hN.comp continuous_snd.continuousOn (fun t ht=>(hUmem t ht).2)
  have hEntry (i j : Fin k) :
      ContinuousOn (fun t : (Fin k→X) × X=>normalMatrix N J (T t) i j) U := by
    change ContinuousOn (fun t : (Fin k→X) × X=>
      N (t.2+P (t.1 i)) (J (Pi.single j 1))-N t.2 (J (Pi.single j 1))) U
    exact ((hc i).clm_apply continuousOn_const).sub (hc0.clm_apply continuousOn_const)
  have hMC : ContinuousOn M U := by
    simp only [M,Matrix.det_apply]
    fun_prop
  let W : Set ((Fin k→X) × X) := U ∩ {x | M x≠0}
  have hW : IsOpen W :=
    hMC.isOpen_inter_preimage hU (isOpen_ne_fun continuous_id continuous_const)
  let t : (Fin k→X) × X := (fun i=>y i-q,q)
  have hEq : T t=(y,q) := by
    refine Prod.ext (funext fun i=>?_ ) rfl
    change q+P (y i-q)=y i
    rw [hP]
    abel
  have hWt : t∈W := by
    refine ⟨?_ ,?_⟩
    · change T t∈(Set.pi univ (fun _=>B) ×ˢ B)
      rw [hEq]
      exact ⟨Set.mem_univ_pi.mpr hy,hq⟩
    · change (normalMatrix N J (T t)).det≠0
      exact hEq.symm ▸ det_ne_zero_of_normalJacobian_invertible N J (y,q) hRank
  have hDA := (dense_pi univ (fun (_ : Fin k) _=>hA)).prod hA
  obtain ⟨s,hs,hsA⟩ := hDA.inter_open_nonempty W hW ⟨t,hWt⟩
  exact ⟨s.2,s.1,⟨hsA.2,(hUmem s hs.1).2⟩,
    (fun i=>⟨mem_univ_pi.mp hsA.1 i,(hUmem s hs.1).1 i⟩),
    normalJacobian_invertible _ _ _ hs.2⟩

#print axioms dense_projected_pairs_preserve_rank
end ProductFibres.DenseProjectedPairs
