import SliceOscillations.Extrema.UpperEnvelope

/-! A positive vanishing buffer ensures strict pointwise domination
and preserves convergence in mean. The empirical cost follows from
the single-coordinate window law. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Excess

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Approximation

def buffer (n : ℕ) (x : Torus) := UpperEnvelope.roof n x + Truncation.radius n

theorem continuous (n : ℕ) : Continuous (buffer n) :=
  (UpperEnvelope.continuous n).add continuous_const

theorem strict (n : ℕ) (x : Torus) : Angles.phase x < buffer n x :=
  (UpperEnvelope.lower n x).trans_lt (lt_add_of_pos_right _ (by unfold Truncation.radius; positivity))

theorem bound (n : ℕ) (x : Torus) : buffer n x ∈ Icc 0 26 := by
  refine ⟨(Statistics.nonneg _).trans (strict _ _).le,?_⟩
  have a : Truncation.radius n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  unfold buffer
  linarith [UpperEnvelope.cap n x]

theorem point (x : Torus) : Tendsto (fun n => buffer n x) atTop (𝓝 (Angles.phase x)) := by
  simpa only [buffer,add_zero] using (UpperEnvelope.limit x).add Truncation.limit

def delta (g : Torus → ℝ) (x : Torus) := |Angles.phase x - g x|

def errorMean (g : Torus → ℝ) := ErgodicMean.mean volume (delta g)

theorem limit : Tendsto (fun n => errorMean (buffer n)) atTop (𝓝 0) := by
  have conv : Tendsto (fun n => ∫ x, delta (buffer n) x) atTop
      (𝓝 (∫ _x : Torus, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 26) ?_ (integrable_const _) ?_ ?_
    · exact fun n =>
        (Angles.phase_meas.sub (continuous n).measurable).abs.aestronglyMeasurable
    · intro n
      filter_upwards with x
      rw [delta,Real.norm_of_nonneg (abs_nonneg _),abs_of_nonpos (sub_nonpos.mpr (strict n x).le)]
      linarith [(bound n x).2,Statistics.nonneg x]
    filter_upwards with x
    simpa only [delta,sub_self,abs_zero] using
      ((tendsto_const_nhds (x := Angles.phase x)).sub (point x)).abs
  simpa only [errorMean,ErgodicMean.mean,integral_zero,zero_div] using
    conv.div_const ((volume : Measure Torus).real univ)

theorem empirical {x : Torus} {a : ℕ → ℝ} (law : WindowLaw.Law (e x) a)
    {g : Torus → ℝ} (c : Continuous g) :
    Tendsto (Averages.Maximal.avg (error a x g)) atTop (𝓝 (errorMean g)) := by
  let φ := fun w : Circle × (Fin 1 → ℝ) => |w.2 0 - g (e.symm w.1)|
  have b : Continuous φ :=
    (((continuous_apply 0).comp continuous_snd).sub
      (c.comp (e.symm.continuous.comp continuous_fst))).abs
  have t := law 1 (fun _ => 0) φ b
  simp only [φ,Windows.read,WindowLaw.directions,WindowLaw.joint,
    ← Rotation.step,e.symm_apply_apply,zero_smul,add_zero] at t
  exact t

theorem small {x : Torus} {a : ℕ → ℝ} (law : WindowLaw.Law (e x) a)
    {δ : ℝ} (p : 0 < δ) :
    ∃ g : Torus → ℝ, Continuous g ∧ (∀ z, Angles.phase z < g z) ∧
      (∀ z, g z ∈ Icc 0 26) ∧ ∀ᶠ n in atTop, Averages.Maximal.avg (error a x g) n < δ := by
  obtain ⟨n,t⟩ := (limit.eventually (gt_mem_nhds p)).exists
  exact ⟨buffer n,continuous n,strict n,bound n,(empirical law (continuous n)).eventually
    (gt_mem_nhds t)⟩

end SliceOscillations.Extrema.Excess
