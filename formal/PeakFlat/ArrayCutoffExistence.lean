import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Supply the smooth compact cutoff required by the normalized
small-ball proof without adding any analytic hypothesis. -/
noncomputable section
namespace PeakFlat.ArrayCutoffExistence
open Metric
open scoped SchwartzMap

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

theorem exists_array_cutoff :
    ∃ χ : 𝓢(W,ℂ), (∀ u,‖u‖≤1 → χ u=1) ∧
      (∀ u,‖χ u‖≤1) ∧ (∀ u,2≤‖u‖ → χ u=0) := by
  let b : ContDiffBump (0:W) := ⟨1,2,zero_lt_one,by norm_num⟩
  let F (u : W) : ℂ := b u
  have hF : ContDiff ℝ (↑(⊤:ENat) : WithTop ENat) F :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hSupport : HasCompactSupport F := by
    apply b.hasCompactSupport.mono
    intro u hu
    exact fun hz=>hu (by simp only [F,hz,Complex.ofReal_zero])
  refine ⟨hSupport.toSchwartzMap hF,?_ ,?_ ,?_ ⟩
  · intro u hu
    change (b u:ℂ)=1
    rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hu),Complex.ofReal_one]
  · intro u
    change ‖(b u:ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  · intro u hu
    change (b u:ℂ)=0
    rw [b.zero_of_le_dist (by simpa only [dist_zero_right] using hu),Complex.ofReal_zero]

#print axioms exists_array_cutoff
end PeakFlat.ArrayCutoffExistence
