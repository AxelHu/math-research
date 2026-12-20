import SliceOscillations.Orbit
import SliceOscillations.Averages.Along

/-! Any direction of short projection has an open neighbourhood which
forces all sufficiently late actual counts to be small. The neighbourhood is
chosen before the observation, using one fixed finite interval cover. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.LocalControl

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Averages GPExceptionalDirections

def Admissible (v : Circle) (y : ℝ) : Prop :=
  0 < Offsets.density v y ∧ Intervals.Law v y

def Safe (ε : ℝ) (U : Set Circle) : Prop :=
  ∀ {v : Circle} {y : ℝ}, Admissible v y →
    ∀ᶠ n in atTop, v * spin n ∈ U → |CountLaw.sample v y n| < ε

theorem budget_real (v : Circle) (y : ℝ) (n : ℕ) :
    ENNReal.ofReal (Transfer.Graph.B v y n) = budget v n y := by
  rw [Transfer.Graph.B,budget,localBudget,weight,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

theorem near {w : Circle} {ε : ℝ} (p : 0 < ε) (a : volume (N w) < ENNReal.ofReal ε) :
    ∃ U : Set Circle, IsOpen U ∧ w ∈ U ∧ Safe ε U := by
  obtain ⟨V,sub,op,small⟩ := (N w).exists_isOpen_lt_of_lt _ (μ := volume) a
  have compact : IsCompact (N w) := tiny.compact.image (continuous_project w)
  obtain ⟨h,F,G,hh,go,ng,cover,inside⟩ := Mesh.cover compact op sub
  obtain ⟨U,b,o,m⟩ := _root_.mem_nhds_iff.mp (GPExceptionalTopology.stable tiny.compact go ng)
  refine ⟨U,o,m,fun {v y} obs => ?_⟩
  have fin : volume V ≠ ∞ := (small.trans_le le_top).ne
  have z : volume.real V < ε := by
    have e := (ENNReal.toReal_lt_toReal fin ENNReal.ofReal_ne_top).mpr small
    rwa [ENNReal.toReal_ofReal p.le] at e
  have cost := (Mesh.cost hh inside fin).trans_lt z
  have est := (Along.scan_limit obs.2 hh F).eventually
    (gt_mem_nhds (mul_lt_mul_of_pos_right cost obs.1))
  filter_upwards [est] with n t d
  have c : N (v * spin n) ⊆ G := b d
  have bound := (Along.upper y (n := n) (v := v) (c.trans cover)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos p obs.1)).mpr t)
  rw [← budget_real] at bound
  have low : 0 ≤ Transfer.Graph.B v y n := by unfold Transfer.Graph.B; positivity
  rw [CountLaw.sample,abs_of_nonneg (div_nonneg low obs.1.le)]
  exact (div_lt_iff₀ obs.1).mpr ((ENNReal.ofReal_lt_ofReal_iff (mul_pos p obs.1)).mp bound)

theorem dark {w : Circle} (d : w ∈ GPSharpness.dark) {ε : ℝ} (p : 0 < ε) :
    ∃ U : Set Circle, IsOpen U ∧ w ∈ U ∧ Safe ε U :=
  near p ((GPSharpness.zero d).trans_lt (ENNReal.ofReal_pos.mpr p))

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    Admissible (Circle.exp θ) y := by
  filter_upwards [Orbit.Main.all,Transfer.Period.all] with θ h l
  filter_upwards [h,ae_restrict_of_ae l] with y a b
  exact ⟨a.1,b⟩

end SliceOscillations.Visits.LocalControl
