import SliceOscillations.Scalars.Bernoulli

/-! The prefix average contracts mean absolute differences between
two tests. The initial and final offset laws need not coincide. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Distance

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Prefix Tests

def d (v : Circle) (f g : ℝ → ℝ) := ∫ y, |f y - g y| ∂sigma v

def mean (v : Circle) (f : ℝ → ℝ) := ∫ y, f y ∂sigma v

def flat (b : ℝ) (_ : ℝ) := b

theorem constant (b : ℝ) : Test (flat b) :=
  ⟨measurable_const,|b|,fun _ => le_rfl⟩

theorem nonneg (v : Circle) (f g : ℝ → ℝ) : 0 ≤ d v f g :=
  integral_nonneg fun _ => abs_nonneg _

theorem constants (v : Circle) (b a : ℝ) : d v (flat b) (flat a) = |b-a| := by
  simp [d,flat]

variable {f g h : ℝ → ℝ}

theorem triangle (v : Circle) (a : Test f) (b : Test g) (c : Test h) :
    d v f h ≤ d v f g + d v g h := by
  have i := Tests.finite (Tests.difference a b) (sigma v)
  have j := Tests.finite (Tests.difference b c) (sigma v)
  rw [d,d,d,← integral_add i j]
  exact integral_mono (Tests.finite (Tests.difference a c) _) (i.add j)
    (fun _ => abs_sub_le _ _ _)

theorem gap (v : Circle) (a : Test f) (b : Test g) :
    |mean v f - mean v g| ≤ d v f g := by
  rw [mean,mean,← integral_sub (Tests.finite a _) (Tests.finite b _)]
  exact abs_integral_le_integral_abs

theorem contract (v : Circle) (a : Test f) (b : Test g) (k : ℕ) :
    d (v * spin k) (avg v k f) (avg v k g) ≤ d v f g := by
  let g' := Tests.difference a b
  refine le_trans ?_ (Bernoulli.preserves g' v k).le
  exact integral_mono (Tests.finite (Tests.difference (average a v k) (average b v k)) _)
    (Tests.finite (average g' v k) _) (Prefix.oscillation _ _ _ _)

theorem pointwise (v : Circle) (a : Test f) (b : Test g) {ε : ℝ}
    (u : ∀ z ∈ N v, |f z - g z| ≤ ε) : d v f g ≤ ε := by
  have cmp := integral_mono_ae (Tests.finite (Tests.difference a b) (sigma v))
    (integrable_const ε) ((Bernoulli.support v).mono u)
  simpa only [integral_const,probReal_univ,one_smul] using cmp

theorem ordered (v : Circle) (a : Test f) (b : Test g) (u : f ≤ᵐ[sigma v] g) :
    d v f g = mean v g - mean v f := by
  rw [mean,mean,← integral_sub (Tests.finite b _) (Tests.finite a _)]
  refine integral_congr_ae ?_
  filter_upwards [u] with z p
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr p)]

end SliceOscillations.Scalars.Distance
