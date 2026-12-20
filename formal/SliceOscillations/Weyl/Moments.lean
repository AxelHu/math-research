import SliceOscillations.Weyl.MaxPair

/-! The angular second moment is strictly positive. The majorant error
is controlled by the same angular increment that governs fixed lags. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Moments

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Paths Tracks MaxPair

def jump (k : ℕ) (z : Torus) := Angles.phase (turn k z) - Angles.phase z

theorem bounds (z : Torus) : Angles.phase z ∈ Icc (0:ℝ) 25 := Angles.bound _

theorem square_integrable {f : Torus → ℝ} (h : Measurable f) (b : ∀ z, |f z| ≤ 25) :
    Integrable (fun z => (f z)^2) Stationary.base := by
  refine (integrable_const ((25:ℝ)^2)).mono' (h.pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (b z) _

theorem phase : Integrable (fun z => (Angles.phase z)^2) Stationary.base :=
  square_integrable Angles.phase_meas fun z => by
    rw [abs_of_nonneg (bounds z).1]
    exact (bounds z).2

theorem moment_eq : moment = ∫ z, (Angles.phase z)^2 ∂Stationary.base := by
  simp only [moment,Radial.angular,MaxPair.square,Tracks.graph,Scalars.Proportions.first]

theorem positive : 0 < moment := by
  rw [moment_eq]
  have h : 0 ≤ fun z => (Angles.phase z)^2 := fun z => sq_nonneg _
  refine (integral_nonneg h).lt_of_ne ?_
  intro e
  have u := (integral_eq_zero_iff_of_nonneg h phase).mp e.symm
  obtain ⟨z,b,d⟩ := (u.and (Stationary.lift_ae LengthLaw.pos)).exists
  exact (sq_pos_of_pos d).ne' b

theorem cost {x : Torus} {y : ℝ} (h : Paths.Main.Good x y) (k : ℕ) :
    (∫ z, (jump k z)^2 ∂Stationary.base) = Differences.cost k := by
  rw [← Differences.angular h k]
  simp only [Radial.angular,Differences.test,Tracks.graph,Scalars.Proportions.first,jump]

theorem estimate {x : Torus} {y : ℝ} (h : Paths.Main.Good x y) (k : ℕ) {δ : ℝ}
    (t : 0 < δ) :
    population k ≤ moment + δ + (625/δ) * Differences.cost k := by
  have f := Angles.phase_meas.comp (continuous_turn k).measurable
  have i : Integrable (fun z => (jump k z)^2) Stationary.base := by
    apply square_integrable (f := jump k) (f.sub Angles.phase_meas)
    intro z
    rw [jump,abs_le]
    obtain ⟨a,b⟩ := bounds z
    obtain ⟨c,d⟩ := bounds (turn k z)
    constructor <;> linarith
  have j : Integrable (fun z => (max (Angles.phase z) (Angles.phase (turn k z)))^2)
      Stationary.base := by
    apply square_integrable (Angles.phase_meas.max f)
    intro z
    rw [abs_of_nonneg ((bounds z).1.trans (le_max_left _ _))]
    exact max_le (bounds z).2 (bounds _).2
  have u := integral_mono j ((phase.add (integrable_const δ)).add (i.const_mul (625/δ)))
    (fun z => MaxPair.point (bounds z) (bounds (turn k z)) t)
  rw [integral_add' (phase.add (integrable_const δ)) (i.const_mul (625/δ)),
    integral_add' phase (integrable_const δ),integral_const,probReal_univ,one_smul,
    integral_const_mul,cost h k,← moment_eq,← MaxPair.profile] at u
  exact u

end SliceOscillations.Weyl.Moments
