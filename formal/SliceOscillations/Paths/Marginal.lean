import SliceOscillations.Paths.Stationary

/-! Every stationary law has uniform angular marginal, by integrating the
pointwise equidistribution theorem against that law. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Marginal

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Stationary Averages.Maximal

variable {μ : Measure Space} [IsProbabilityMeasure μ]

def series (f : Torus → ℝ) (n : ℕ) (p : Space) := avg (fun j => f (turn j p.1)) n

theorem continuous_series {f : Torus → ℝ} (h : Continuous f) (n : ℕ) :
    Continuous (series f n) := by
  unfold series avg
  exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
    h.comp ((continuous_turn i).comp continuous_fst))

theorem bound {f : Torus → ℝ} {C : ℝ} (p : 0 ≤ C) (b : ∀ z, ‖f z‖ ≤ C)
    (n : ℕ) (w : Space) : ‖series f n w‖ ≤ C := by
  by_cases t : n = 0
  · simpa [series,avg,t] using p
  have a := AverageBound.uniform
    (u := fun j => f (turn j w.1)) (v := fun _ => 0) (a := C)
    (fun i => by rw [sub_zero,← Real.norm_eq_abs];exact b _) (Nat.pos_of_ne_zero t)
  simpa only [series,avg,Finset.sum_const_zero,mul_zero,sub_zero,Real.norm_eq_abs] using a

theorem read (h : Fixed μ) {f : Torus → ℝ} (c : Continuous f)
    {C : ℝ} (b : ∀ z, ‖f z‖ ≤ C) {n : ℕ} (t : 0 < n) :
    ∫ p, series f n p ∂μ = ∫ p, f p.1 ∂μ := by
  have i (j : ℕ) : Integrable (fun p : Space => f (turn j p.1)) μ :=
    (integrable_const C).mono'
      (c.comp ((continuous_turn j).comp continuous_fst)).measurable.aestronglyMeasurable
      (ae_of_all _ fun _ => b _)
  have e (j : ℕ) : (∫ p : Space, f (turn j p.1) ∂μ) = ∫ p, f p.1 ∂μ :=
    invariant h j (f := fun p => f p.1) (c.measurable.comp measurable_fst)
  unfold series avg
  rw [integral_const_mul,integral_finset_sum _ fun j _ => i j]
  simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

theorem angular (h : Fixed μ) : μ.map Prod.fst = Stationary.base := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    Stationary.mean]
  have c := f.continuous
  have b (z : Torus) : ‖f z‖ ≤ ‖f‖ := f.norm_coe_le_norm z
  have lim : Tendsto (fun n => ∫ p, series f n p ∂μ) atTop
      (𝓝 (∫ _ : Space, ErgodicMean.mean volume f ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) ?_ (integrable_const _) ?_ ?_
    · exact fun n => (continuous_series c n).measurable.aestronglyMeasurable
    · exact fun n => ae_of_all _ fun p => bound (norm_nonneg f) b n p
    exact ae_of_all _ fun p => LagLaw.sample c p.1
  rw [integral_const,probReal_univ,one_smul] at lim
  refine tendsto_nhds_unique ?_ lim
  exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n a => (read h c b a).symm)

end SliceOscillations.Paths.Marginal
