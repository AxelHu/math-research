import CriticalNullity.Transfer
import CriticalNullity.Density
import Mathlib.MeasureTheory.Measure.Prod

/-! Local comparisons on a metric probability space. A core is the inverse
image of one box. Its enlargement contains the required balls around all
points of the core. The map to the model space records only evaluations. -/

open MeasureTheory Metric Filter Finset
noncomputable section

namespace CriticalNullity

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y]
variable {μ : Measure X} [IsProbabilityMeasure μ] {w d : ℕ → ℝ}

lemma charges_exp_integrable [SecondCountableTopology X] (hw : ∀ i, 0 ≤ w i)
    {c : ℝ} (hc : 0 ≤ c) (n L : ℕ) :
    Integrable (fun x => Real.exp (c * charges μ d w n L x)) μ := by
  have measurable_ball (r : ℝ) : Measurable (fun x => μ.real (closedBall x r)) := by
    have hs : MeasurableSet {p : X × X | dist p.2 p.1 ≤ r} :=
      measurableSet_le (measurable_snd.dist measurable_fst) measurable_const
    exact (measurable_measure_prodMk_left (ν := μ) hs).ennreal_toReal
  have hcharge : Measurable (charges μ d w n L) :=
    Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_ball _)
  apply (integrable_const (Real.exp (c * window w n L))).mono'
    (measurable_const.mul hcharge).exp.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_of_le_one_right (hw _) measureReal_le_one) hc)

def partialKernel (k : ℕ → C(Y × Y, ℝ)) (L : ℕ) : C(Y × Y, ℝ) :=
  ∑ i ∈ range L, k i

/-- The law field specifies the normalized push-forward with continuous
tests. This also admits an arbitrary probability on a patch of zero mass. -/
structure Patch (μ : Measure X) (d w : ℕ → ℝ) (k : ℕ → C(Y × Y, ℝ)) (n : ℕ) where
  core : Set X
  thick : Set X
  measurable : MeasurableSet core
  included : core ⊆ thick
  loc : X → Y
  profile : Profile Y
  scale : profile.1 = μ.real thick * w n
  law : ∀ f : C(Y, ℝ), IntegrableOn (fun x => f (loc x)) thick μ ∧
    (∫ x in thick, f (loc x) ∂μ) =
      μ.real thick * ∫ y, f y ∂(profile.2 : Measure Y)
  positive : ∀ i z, 0 ≤ k i z
  inside : ∀ x ∈ core, ∀ i, closedBall x (d (n + i)) ⊆ thick
  test : ∀ x ∈ core, ∀ i, ∀ y ∈ closedBall x (d (n + i)),
    w (n + i) ≤ w n * k i (loc x, loc y)

namespace Patch

variable {k : ℕ → C(Y × Y, ℝ)} {n : ℕ} (P : Patch μ d w k n)

lemma at_level (hw : 0 ≤ w n) (x : X) (hx : x ∈ P.core) (i : ℕ) :
    w (n + i) * μ.real (closedBall x (d (n + i))) ≤
      ∫ y in P.thick, w n * k i (P.loc x, P.loc y) ∂μ := by
  let s := closedBall x (d (n + i))
  let f := (k i).curry (P.loc x)
  have hs : s ⊆ P.thick := P.inside x hx i
  have hi : IntegrableOn (fun y => w n * k i (P.loc x, P.loc y)) P.thick μ :=
    (P.law f).1.const_mul _
  calc
    _ = ∫ _ in s, w (n + i) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in s, w n * k i (P.loc x, P.loc y) ∂μ :=
      setIntegral_mono_on (integrableOn_const) (hi.mono_set hs)
        measurableSet_closedBall (P.test x hx i)
    _ ≤ _ := setIntegral_mono_set hi
      (Eventually.of_forall fun _ => mul_nonneg hw (P.positive i _)) hs.eventuallyLE

lemma local_bound (hw : 0 ≤ w n) (x : X) (hx : x ∈ P.core) (L : ℕ) :
    charges μ d w n L x ≤ potential (partialKernel k L) P.profile (P.loc x) := by
  let f := (partialKernel k L).curry (P.loc x)
  have hi (i : ℕ) (_ : i ∈ range L) :
      Integrable (fun y => w n * k i (P.loc x, P.loc y)) (μ.restrict P.thick) :=
    (P.law ((k i).curry (P.loc x))).1.const_mul _
  apply (sum_le_sum fun i (_ : i ∈ range L) => P.at_level hw x hx i).trans
  rw [← integral_finset_sum _ hi]
  have he (y : X) : (∑ i ∈ range L, w n * k i (P.loc x, P.loc y)) =
      w n * f (P.loc y) := by
    rw [← mul_sum]
    simp [f, partialKernel, ContinuousMap.sum_apply]
  simp_rw [he]
  rw [integral_const_mul, (P.law f).2, potential, P.scale]
  apply le_of_eq
  rw [← mul_assoc, mul_comm (w n)]
  rfl

end Patch

end CriticalNullity
