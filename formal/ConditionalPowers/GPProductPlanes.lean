import ConditionalPowers.GPProductRanks

/-! The concrete two-dimensional application of the product theorem.
Both the rank defect and the remainder have dimension at most zero. -/

noncomputable section
set_option maxHeartbeats 2600000
namespace ConditionalPowers.GPProductPlanes

open Set Function GaussianPins MeasureTheory
open scoped ENNReal
open GPProductModel OriginalGPDarkLaw GPLinearObservation GPProductRanks
open FibreMeasure OriginalPlaneSetPassage OriginalCountablePlanes

/-- Apply the full product theorem to the coding law itself. -/
theorem planes :
    Except 1 0 0 (Good tiny.natural (exponent-1)) := by
  classical
  let basis := Complex.basisOneI
  have analytic : AnalyticOnNhd ℝ e univ :=
    fun _ _ => e.toContinuousLinearMap.analyticAt _
  have rho : (law.restrict univ).map e = tiny.natural := by
    rw [Measure.restrict_univ,GPProductModel.identity]
  have source : exactLocal ((law.restrict univ).map e) exponent :=
    rho.symm ▸ OriginalGPDarkLaw.source.2
  have conclusion := ProductProjection.measure_and_approximant
    (I:=Unit) (Letters:=Letters) (T:=T) (F:=ℂ) (Z:=ℂ)
    (k:=1) (q:=1) (m:=2) (ι:=Bool) (by decide)
    p weights L b code (fun _ => tiny.code_continuous.measurable) recurrence
    d scales norms coded e basis e e.continuous.measurable univ isOpen_univ analytic
    (fun y _ => (full y).le) ⟨0,mem_univ _,full 0⟩
    V true rfl GPSharpness.cost rfl
    (by
      intro i hi
      cases i
      · exact zero_lt_one.trans OriginalGPDarkLaw.big
      exact (hi rfl).elim)
    exponent (by simpa using OriginalGPDarkLaw.big) test
    label label semicont observation semicont observation low attained attained
    exponent GPProductModel.span isPreconnected_univ sourceED source
  have h : Except 1 ((1*(2-1)+1-⌈exponent⌉₊ : ℕ) : ℝ≥0∞)
      ((1*(2-1)-1 : ℕ) : ℝ≥0∞)
      (Good ((law.restrict univ).map e) (exponent-(1 : ℕ))) :=
    conclusion.2.1
  have same (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (eq : μ = ν) :
      Good μ (exponent-1) = Good ν (exponent-1) := by
    subst ν
    rfl
  norm_num [GPProductRanks.ceil] at h
  rw [same _ _ rho] at h
  exact h

/-- A single exceptional set in the space of orthogonal projection
operators. No source, lifting or incidence hypotheses remain. -/
theorem operators :
    ∃ E : Set (ℂ →L[ℝ] ℂ), dimH E = 0 ∧
    ∀ K : Submodule ℝ ℂ, Module.finrank ℝ K = 1 → K.starProjection ∉ E →
      Good tiny.natural (exponent-1) K := by
  obtain ⟨B,R,_,b,_,r,h⟩ := planes
  refine ⟨Bad 1 B ∪ R,?_,h⟩
  rw [dimH_union]
  exact le_antisymm (max_le b r) bot_le

end ConditionalPowers.GPProductPlanes
