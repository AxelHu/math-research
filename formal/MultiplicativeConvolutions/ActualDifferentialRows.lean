import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Matrix entries of the actual Fréchet differential are analytic on
the same open domain. Matrix multiplication is the differential, not
an independently supplied proxy matrix. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualDifferentialRows
open Set Finset Matrix
open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def differentialMatrix (F : (I→ℝ)→(J→ℝ)) (x : I→ℝ) : Matrix J I ℝ :=
  fun i j => (fderiv ℝ F x (Pi.single j 1)) i

theorem differentialMatrix_analytic {Ω : Set (I→ℝ)} {F : (I→ℝ)→(J→ℝ)}
    (hF : AnalyticOnNhd ℝ F Ω) (i : J) (j : I) :
    AnalyticOnNhd ℝ (fun x=>differentialMatrix F x i j) Ω := by
  intro x hx
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1=>I→ℝ) (J→ℝ) (fun _=>Pi.single j 1)
  let proj : (J→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj i
  have H := ((proj.comp L).analyticAt (iteratedFDeriv ℝ 1 F x)).comp
    ((hF.iteratedFDeriv 1) x hx)
  change AnalyticAt ℝ (fun z=>(iteratedFDeriv ℝ 1 F z (fun _=>Pi.single j 1)) i) x at H
  simpa only [iteratedFDeriv_one_apply,differentialMatrix] using H

omit [Fintype J] in
theorem differentialMatrix_mulVec (F : (I→ℝ)→(J→ℝ)) (x v : I→ℝ) :
    differentialMatrix F x *ᵥ v=fderiv ℝ F x v := by
  classical
  have hv : (∑ j, v j • (Pi.single j (1:ℝ) : I→ℝ))=v := by
    ext i
    simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  calc
    _ = ∑ j, v j • fderiv ℝ F x (Pi.single j 1) := by
      rw [Matrix.mulVec_eq_sum]
      simp only [op_smul_eq_smul]
      rfl
    _ = fderiv ℝ F x (∑ j, v j • (Pi.single j (1:ℝ) : I→ℝ)) := by simp
    _ = _ := by rw [hv]

end MultiplicativeConvolutions.ActualDifferentialRows
