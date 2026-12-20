import SliceOscillations.Scalars.Oscillation
import SliceOscillations.Scalars.Transport

/-! Convergence to the initial mean on a moving sequence of probability
spaces. It holds for each bounded Borel test and every starting direction. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Mixing

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Prefix Tests Distance Densities Residual

theorem all {f : ℝ → ℝ} (a : Test f) (v : Circle) :
    Tendsto (fun k => d (v * spin k) (avg v k f) (flat (mean v f))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨g,q⟩ := Tests.near a v (show 0 < ε/4 by positivity)
  have b := Tests.continuous g
  have r : d v f g ≤ ε/4 := q
  have s := (gap v a b).trans r
  filter_upwards [Oscillation.uniform v g (show 0 < ε/4 by positivity)] with k h
  have t := triangle (v * spin k) (Tests.average a v k) (Tests.average b v k)
    (constant (mean v f))
  have u := triangle (v * spin k) (Tests.average b v k) (constant (mean v g))
    (constant (mean v f))
  rw [constants,abs_sub_comm] at u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Distance.nonneg _ _ _)]
  exact lt_of_le_of_lt (t.trans (add_le_add ((contract v a b k).trans r)
    (u.trans (add_le_add h s)))) (by linarith)

def regular (v : Circle) : Prop :=
  sigma v ≪ volume ∧ volume.restrict (N v) ≪ sigma v ∧ 0 < Distribution.Angles.len v

def typical (x : Torus) : Prop := ∀ i, regular (direction x i)

theorem regular_ae : ∀ᵐ x : Torus, regular (e x) := by
  refine Distribution.LengthLaw.toTorus (P := regular) ?_
  filter_upwards [GPLocalSlices.almost_everywhere] with θ h
  exact ⟨h.1.trans Measure.absolutelyContinuous_restrict,h.2.1,
    ENNReal.toReal_pos h.2.2.1.ne' (ne_top_of_le_ne_top (by norm_num) (N_length _))⟩

theorem typical_ae : ∀ᵐ x ∂Paths.Stationary.base, typical x := by
  apply Paths.Stationary.lift_ae
  unfold typical
  refine ae_all_iff.mpr fun i => ?_
  have h : MeasurePreserving (Paths.Tracks.turn i) volume volume :=
    measurePreserving_add_right volume (i • Rotation.shift)
  have a := h.quasiMeasurePreserving.ae regular_ae
  exact a

def score (p : Paths.Tracks.Space) (η : ℕ → Measure ℝ) (i : ℕ) :=
  mean (direction p.1 i) (value (η i))

variable {p : Paths.Tracks.Space} {η : ℕ → Measure ℝ}

theorem defect (h : Lift p η) (t : typical p.1) (i k : ℕ) :
    d (direction p.1 (i+k)) (value (η (i+k))) (avg (direction p.1 i) k (value (η i))) =
      score p η i - score p η (i+k) := by
  have a := (Transport.lifted h i k).filter_mono (t (i+k)).1.ae_le
  rw [Distance.ordered _ (residual _) (Tests.average (residual _) _ _) a]
  congr 1
  rw [Residual.shift]
  exact Bernoulli.preserves (residual _) _ _

end SliceOscillations.Scalars.Mixing
