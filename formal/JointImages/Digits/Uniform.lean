import JointImages.Digits.BallCodes
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The actual product and output laws

The uniform law of the array is a product on all rectangles. Its image
support consists of the exact sums, with repeated outputs counted once.
The probability of a ball, in contrast, counts all assignments.
-/

open Finset
open scoped Classical
noncomputable section
namespace JointImages.Digits

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : I → E} {A : Finset ℝ}

def arrayLaw (I : Type*) [Fintype I] [DecidableEq I] {A : Finset ℝ} (ha : A.Nonempty) :
    PMF (I → ↥A) :=
  letI := ha.to_subtype
  PMF.uniformOfFintype (I → ↥A)

/-- Joint probability on every rectangle, including events of probability zero. -/
theorem uniform_rectangle (ha : A.Nonempty) (T : I → Finset ↥A) :
    ((arrayLaw I ha).toOuterMeasure {x | ∀ i, x i ∈ T i}).toReal =
      ∏ i, (((T i).card : ℝ) / A.card) := by
  letI := ha.to_subtype
  have he : {x : I → ↥A | ∀ i, x i ∈ T i} = (↑(Fintype.piFinset T) : Set (I → ↥A)) := by
    ext x
    exact Fintype.mem_piFinset.symm
  rw [he]
  unfold arrayLaw
  rw [PMF.uniformOfFintype, PMF.toOuterMeasure_uniformOfFinset_apply]
  simp only [mem_coe, filter_mem_eq_inter, univ_inter]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Fintype.card_coe, Fintype.card_piFinset, Fintype.card_fun,
    card_univ, Nat.cast_prod, Nat.cast_pow,
    prod_div_distrib, prod_const]

def outputLaw (v : I → E) (ha : A.Nonempty) : PMF E :=
  (arrayLaw I ha).map (value v)

theorem output_support (v : I → E) (ha : A.Nonempty) :
    (outputLaw v ha).support = (↑(vectorOutputs v A) : Set E) := by
  letI := ha.to_subtype
  rw [outputLaw, PMF.support_map, vectorOutputs, coe_image, coe_univ]
  simp [arrayLaw]

variable [MeasurableSpace E] [OpensMeasurableSpace E]

theorem output_ball_eq (v : I → E) (ha : A.Nonempty) (y : E) (r : ℝ) :
    ((outputLaw v ha).toMeasure (Metric.closedBall y r)).toReal =
      ((hits v A y r).card : ℝ) / (A.card : ℝ) ^ Fintype.card I := by
  letI := ha.to_subtype
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_closedBall, outputLaw,
    PMF.toOuterMeasure_map_apply]
  have he : value v (A := A) ⁻¹' Metric.closedBall y r =
      (↑(hits v A y r) : Set (I → ↥A)) := by
    ext x
    simp [hits, Metric.mem_closedBall, dist_eq_norm]
  rw [he]
  unfold arrayLaw
  rw [PMF.uniformOfFintype, PMF.toOuterMeasure_uniformOfFinset_apply]
  simp only [mem_coe, filter_mem_eq_inter, univ_inter]
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Fintype.card_coe, Fintype.card_fun, card_univ,
    Nat.cast_pow]

theorem Frame.probability (F : Frame v) (ha : A.Nonempty) (C : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hs : Separated δ A) (y : E) :
    ((outputLaw v ha).toMeasure (Metric.closedBall y (C * δ))).toReal ≤
      (F.cost C : ℝ) / (A.card : ℝ) ^ imageRank v := by
  rw [output_ball_eq]
  have ha' : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr ha
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hr : imageRank v ≤ Fintype.card I := by
    rw [← F.size]
    exact card_le_univ _
  have hb : ((hits v A y (C * δ)).card : ℝ) ≤
      (A.card : ℝ) ^ (Fintype.card I - imageRank v) * F.cost C := by
    exact_mod_cast F.ball_count C hδ hs y
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (A.card : ℝ) ^ imageRank v)).trans_eq ?_
  rw [mul_comm _ (F.cost C : ℝ), mul_assoc, ← pow_add, Nat.sub_add_cancel hr]

end JointImages.Digits
