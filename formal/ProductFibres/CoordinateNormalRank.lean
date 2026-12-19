import ProductFibres.NormalRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! An onto pin derivative is invertible on a selection from the original
fixed coordinate directions. The available coordinate charts are finite. -/
noncomputable section
namespace ProductFibres.CoordinateNormalRank
open Set Module
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι : Type*} {k : ℕ}

def coordinateDirections (b : Basis ι ℝ V) (j : Fin k→ι) : (Fin k→ℝ)→L[ℝ] V :=
  ((Pi.basisFun ℝ (Fin k)).constr ℝ fun i=>b (j i)).toContinuousLinearMap

theorem coordinateDirections_apply_basis
    (b : Basis ι ℝ V) (j : Fin k→ι) (i : Fin k) :
    coordinateDirections b j (Pi.single i 1)=b (j i) := by
  change ((Pi.basisFun ℝ (Fin k)).constr ℝ fun i=>b (j i)) (Pi.single i 1)=_
  rw [←Pi.basisFun_apply, Basis.constr_basis]

/-- Selecting a nonvanishing coordinate minor requires no change of target
coordinates. Repeated coordinates are already excluded by invertibility. -/
theorem some_coordinate_minor_invertible
    (b : Basis ι ℝ V) (D : V→L[ℝ] (Fin k→ℝ)) (hs : Function.Surjective D) :
    ∃ j : Fin k→ι,(D.comp (coordinateDirections b j)).IsInvertible := by
  classical
  let M := Submodule.span ℝ (range (fun i=>D (b i)))
  have hTop : M=⊤ := by
    change Submodule.span ℝ (range (fun i=>D (b i)))=⊤
    rw [show range (fun i=>D (b i))=D.toLinearMap '' range b by exact Set.range_comp D.toLinearMap b]
    rw [←Submodule.map_span,b.span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr hs]
  have hm : finrank ℝ M=k := by rw [hTop,finrank_top,Module.finrank_fin_fun]
  obtain ⟨w,hw,_,hW⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (range (fun i=>D (b i)))
  have H (i : Fin k) : ∃ j : ι,D (b j)=w (Fin.cast hm.symm i) := hw _
  choose j hj using H
  let v := (Pi.basisFun ℝ (Fin k))
  let T := D.comp (coordinateDirections b j)
  have hT (i : Fin k) : T (v i)=w (Fin.cast hm.symm i) := by
    simp only [T,ContinuousLinearMap.comp_apply,v,Pi.basisFun_apply]
    rw [coordinateDirections_apply_basis,hj]
  have hLI : LinearIndependent ℝ (fun i=>T (v i)) := by
    simp only [hT]
    exact hW.comp (Fin.cast hm.symm) (Fin.cast_injective _)
  have he : (v.constr ℝ (fun i=>T (v i)))=T.toLinearMap := by
    apply v.ext
    intro i
    rw [Basis.constr_basis]
    rfl
  have hBij : Function.Bijective T := by
    have hIn : Function.Injective T := by
      change Function.Injective T.toLinearMap
      rw [←he]
      have hEq : v.constr ℝ (fun i=>T (v i)) =
          Fintype.linearCombination ℝ (fun i=>T (v i)) := by
        ext x
        simp [Basis.constr_apply_fintype,Fintype.linearCombination_apply,v]
      rw [hEq]
      exact (linearIndependent_iff_injective_fintypeLinearCombination.mp hLI)
    exact ⟨hIn,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hIn⟩
  exact ⟨j,⟨(LinearEquiv.ofBijective T.toLinearMap hBij).toContinuousLinearEquiv,rfl⟩⟩

#print axioms some_coordinate_minor_invertible
end ProductFibres.CoordinateNormalRank
