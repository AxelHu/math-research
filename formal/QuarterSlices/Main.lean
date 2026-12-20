import QuarterSlices.Estimates

/-! Theorem 1 in the diameter convention. Assouad exponents here require
centres in the portion being covered and allow arbitrary ambient ball centres. -/

noncomputable section
set_option maxHeartbeats 650000
namespace QuarterSlices

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open SliceOscillations SliceOscillations.Rotation SliceOscillations.Branches
open SliceOscillations.Strips SliceOscillations.Certified

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def assouadExponents (A : Set ℂ) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ B : ℝ, 1 ≤ B ∧
      ∀ (z : ℂ) (δ R : ℝ), 0 < δ → δ ≤ R →
        ∃ F : Finset ℂ, ↑F ⊆ A ∩ closedBall z R ∧
          (F.card:ℝ) ≤ B * (R/δ)^s ∧
          ∀ x ∈ A ∩ closedBall z R, ∃ w ∈ F, dist x w ≤ δ}

theorem all_exponents {σ : ℝ} (p : exponent < σ) (v : Circle) (y : ℝ) :
    σ ∈ assouadExponents (slice v y) := by
  obtain ⟨C,c,_,h⟩ := Estimates.cover p
  have pos := threshold.1.trans p
  have u : 1 ≤ (125:ℝ)^σ := Real.one_le_rpow (by norm_num) pos.le
  exact ⟨pos.le,C*((125:ℝ)^σ)^2,one_le_mul_of_one_le_of_one_le c (one_le_pow₀ u),h v y⟩

theorem assouad (v : Circle) (y : ℝ) :
    (assouadExponents (slice v y)).Nonempty ∧
    sInf (assouadExponents (slice v y)) ≤ exponent := by
  have ne : (assouadExponents (slice v y)).Nonempty :=
    ⟨_,all_exponents threshold.2.1 v y⟩
  have lb : BddBelow (assouadExponents (slice v y)) := ⟨0,fun _ h => h.1⟩
  refine ⟨ne,?_⟩
  by_contra! h
  obtain ⟨σ,p,q⟩ := exists_between h
  exact q.not_ge (csInf_le lb (all_exponents p v y))

theorem hausdorff (v : Circle) (y : ℝ) :
    dimH (slice v y) ≤ ENNReal.ofReal exponent := by
  have f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Estimates.dimension threshold.2.1 v y)
  rw [← ENNReal.toReal_le_toReal f ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal threshold.1.le]
  by_contra! h
  obtain ⟨σ,p,q⟩ := exists_between h
  have t := ENNReal.toReal_mono ENNReal.ofReal_ne_top (Estimates.dimension p v y)
  rw [ENNReal.toReal_ofReal (threshold.1.trans p).le] at t
  exact q.not_ge t

end QuarterSlices
