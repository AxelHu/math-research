import SliceOscillations.Transfer.Unions
import SliceOscillations.Transfer.Error
import SliceOscillations.Transfer.Closure

/-! The Cesàro statement holds for every fixed compact subset of the
angle-offset product. The full-measure set may depend on that subset. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Compact

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Hopf Sections Tests
open Averages.Offsets

def score (A : Set Space) (n : ℕ) (z : Space) :=
  S n (ind A) z - width A (turn z.1 n) * density (e z.1) z.2

def cap (A : Set Space) := volume.real (Prod.snd '' A)

theorem cost_limit {B : Set Space} (b : Model B) {z : Space} (h : Good z) (c : ℝ) :
    Tendsto (fun n => |D B n z| + c * |S n (ind ref) z - density (e z.1) z.2|) atTop
      (𝓝 0) := by
  have t := (unit_limit h).sub (tendsto_const_nhds (x := density (e z.1) z.2))
  simpa only [sub_self,abs_zero,mul_zero,add_zero] using
    (b z h).abs.add (t.abs.const_mul c)

theorem leftover {A : Set Space} (c : IsCompact A) (n : ℕ) (z : Space) :
    |score A n z| ≤ |D A n z| + cap A * |S n (ind ref) z - density (e z.1) z.2| := by
  have le : width A (turn z.1 n) ≤ cap A := by
    apply measureReal_mono _ (c.image continuous_snd).measure_lt_top.ne
    exact fun y h => ⟨_,h,rfl⟩
  have eq : score A n z = D A n z +
      width A (turn z.1 n) * (S n (ind ref) z - density (e z.1) z.2) := by
    unfold score D
    ring
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ width A (turn z.1 n) from measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_right le (abs_nonneg _)

theorem models {A : Set Space} (c : IsCompact A) : Closure.Models area S Good (score A) := by
  intro ε p
  obtain ⟨J,B,b,sub,small⟩ := Cover.cover c (half_pos p)
  let U := ⋃ i ∈ J, B i
  have u : IsCompact U := Cover.compact_union J B b
  have m : MeasurableSet (U \ A) := u.measurableSet.diff c.measurableSet
  have f : area (U \ A) ≠ ∞ := measure_ne_top_of_subset diff_subset u.measure_lt_top.ne
  refine ⟨Error.majorant (U \ A),Error.measurable m,Error.integrable m f,Error.nonneg _,?_,?_⟩
  · rw [Error.integral m f]
    change area.real (U \ A) < ε / 2 at small
    linarith
  intro z h
  refine ⟨_,cost_limit (Unions.finite J B b) h (cap A),?_⟩
  intro n
  refine (leftover c n z).trans ?_
  have a := Error.compare sub c u n z
  rw [add_right_comm]
  exact add_le_add_left a _

theorem window {A : Set Space} (c : IsCompact A) (l u : ℝ) (p : l ≤ u) :
    ∀ᵐ z ∂area, z ∈ strip (Icc l u) → Good z →
      Tendsto (Closure.discrepancy (score A) z) atTop (𝓝 0) := by
  have f : IsCompact (strip (Icc l u)) := isCompact_univ.prod isCompact_Icc
  exact Closure.absolute conservative f.measurableSet f.measure_lt_top.ne (models c)
    (fun _ h => ⟨_,strip_limit h p⟩)

theorem all {A : Set Space} (c : IsCompact A) :
    ∀ᵐ z ∂area, Good z → Tendsto (Closure.discrepancy (score A) z) atTop (𝓝 0) := by
  have many : ∀ᵐ z ∂area, ∀ m : ℕ, z ∈ strip (Icc (-(m:ℝ)) m) → Good z →
      Tendsto (Closure.discrepancy (score A) z) atTop (𝓝 0) :=
    ae_all_iff.mpr fun m => window c _ _ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  filter_upwards [many] with z h
  obtain ⟨m,hm⟩ := exists_nat_gt |z.2|
  exact h m ⟨mem_univ _,abs_le.mp hm.le⟩

end SliceOscillations.Transfer.Compact
