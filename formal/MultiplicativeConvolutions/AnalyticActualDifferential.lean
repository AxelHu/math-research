import MultiplicativeConvolutions.EuclideanRankTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The matrix field used in the incidence proof is the Fréchet
differential of the given analytic map, transported along the canonical
Euclidean coordinate isomorphisms. In particular all entries are
analytic and the field is continuous only where the map is analytic. -/
noncomputable section
namespace MultiplicativeConvolutions.AnalyticActualDifferential
open Set
open scoped Classical
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.CoordinateProjectionParameters
variable {I J : Type*} [Fintype I] [Fintype J]

def transport : ((I→ℝ)→L[ℝ](J→ℝ))→ₗ[ℝ](EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) where
  toFun T := (coords (I:=J)).symm.toLinearMap.toContinuousLinearMap.comp
    (T.comp (coords (I:=I)).toLinearMap.toContinuousLinearMap)
  map_add' T S := by apply ContinuousLinearMap.ext;intro x;change coords.symm ((T+S) (coords x))=_;rw [ContinuousLinearMap.add_apply,map_add];rfl
  map_smul' c T := by apply ContinuousLinearMap.ext;intro x;change coords.symm ((c • T) (coords x))=_;rw [ContinuousLinearMap.smul_apply,map_smul];rfl

def actual (F : (I→ℝ)→J→ℝ) (x : I→ℝ) := transport (fderiv ℝ F x)

theorem actual_continuousOn (F : (I→ℝ)→J→ℝ) {Ω : Set (I→ℝ)} (h : AnalyticOnNhd ℝ F Ω) :
    ContinuousOn (actual F) Ω :=
by
  let T : ((I→ℝ)→L[ℝ](J→ℝ))→L[ℝ](EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) := (transport (I:=I) (J:=J)).toContinuousLinearMap
  exact T.continuous.comp_continuousOn h.fderiv.continuousOn

def readCoef (j : J) (i : I) : ((I→ℝ)→L[ℝ](J→ℝ))→ₗ[ℝ]ℝ where
  toFun T := (T (Pi.single i 1)) j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem actual_entry (F : (I→ℝ)→J→ℝ) (x : I→ℝ) (j : J) (i : I) :
    readMatrix (actual F x) j i=(fderiv ℝ F x (Pi.single i 1)) j := by
  change (coords (coords.symm ((fderiv ℝ F x) (coords (coords.symm (Pi.single i 1)))))) j=_
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem actual_analytic_entries (F : (I→ℝ)→J→ℝ) {Ω : Set (I→ℝ)} (h : AnalyticOnNhd ℝ F Ω) (j : J) (i : I) :
    AnalyticOnNhd ℝ (fun x=>readMatrix (actual F x) j i) Ω := by
  simp only [actual_entry]
  intro x hx
  let L := (readCoef j i).toContinuousLinearMap
  have hL : AnalyticAt ℝ L (fderiv ℝ F x) := L.analyticAt _
  exact hL.comp (h.fderiv x hx)

end MultiplicativeConvolutions.AnalyticActualDifferential
