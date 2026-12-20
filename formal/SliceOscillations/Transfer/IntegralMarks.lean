import SliceOscillations.Transfer.Dense
import SliceOscillations.Transfer.Majorant
import SliceOscillations.Transfer.Period

/-! Absolute Cesàro transfer for any one integrable measurable mark.
The quantifier on the mark precedes the almost-everywhere statements. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.IntegralMarks

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Sections Tests Marks
open Averages.Maximal

variable {g : Space → ℝ}

def regular (g : Space → ℝ) (z : Space) : Prop :=
  Good z ∧ ∀ n, Integrable (fibre g (turn z.1 n)) volume

theorem compare {f : Space → ℝ} (a : Elementary f) {z : Space} (h : regular g z) :
    ∀ᶠ n in atTop, |deviation g n z| ≤
      |deviation f n z| + S n (Majorant.bound (g-f)) z := by
  filter_upwards [Majorant.estimate (g-f) h.1] with n hn
  have eq : deviation g n z = deviation f n z + deviation (g-f) n z := by
    unfold deviation
    rw [map_sub,Pi.sub_apply,total_sub (h.2 n) (a.sections _)]
    ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add_right hn _)

theorem models (m : Measurable g) (i : Integrable g area) :
    Closure.Models area S (regular g) (deviation g) := by
  intro ε p
  obtain ⟨f,small,elem⟩ := Dense.dense i (by positivity : 0 < ε/4)
  let b := Majorant.bound (g-f)
  refine ⟨b,Majorant.measurable (m.sub elem.measurable),
    Majorant.integrable (i.sub elem.integrable),Majorant.nonneg _,?_,?_⟩
  · unfold b
    rw [Majorant.integral (i.sub elem.integrable)]
    simp only [Pi.sub_apply]
    linarith
  intro z h
  let u (n : ℕ) := max 0 (|deviation g n z| - S n b z)
  have t : Tendsto u atTop (𝓝 0) := by
    have l := (elem.limit z h.1).abs
    rw [abs_zero] at l
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := 0)) l (Eventually.of_forall fun _ => le_max_left _ _) ?_
    filter_upwards [compare elem h] with n hn
    exact max_le (abs_nonneg _) (sub_le_iff_le_add.mpr hn)
  exact ⟨u,t,fun n => sub_le_iff_le_add.mp (le_max_right _ _)⟩

theorem window (m : Measurable g) (i : Integrable g area) (r : ℕ) :
    ∀ᵐ z ∂area, z ∈ strip (Icc (-(r:ℝ)) r) → regular g z →
      Tendsto (Closure.discrepancy (deviation g) z) atTop (𝓝 0) := by
  have c : IsCompact (strip (Icc (-(r:ℝ)) r)) := isCompact_univ.prod isCompact_Icc
  exact Closure.absolute conservative c.measurableSet c.measure_lt_top.ne (models m i)
    (fun _ h => ⟨_,strip_limit h.1 (by linarith [Nat.cast_nonneg (α := ℝ) r])⟩)

theorem almost (m : Measurable g) (i : Integrable g area) :
    ∀ᵐ z ∂area, regular g z →
      Tendsto (Closure.discrepancy (deviation g) z) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr (window m i)] with z h
  obtain ⟨r,hr⟩ := exists_nat_gt |z.2|
  exact h r ⟨mem_univ _,abs_le.mp hr.le⟩

theorem sections (i : Integrable g area) :
    ∀ᵐ x : Torus ∂volume, ∀ n, Integrable (fibre g (turn x n)) volume := by
  refine ae_all_iff.mpr fun n => ?_
  exact (measurePreserving_add_right volume (n • Rotation.shift)).quasiMeasurePreserving.ae
    (p := fun a => Integrable (fibre g a) volume) i.prod_right_ae

theorem transfer (m : Measurable g) (i : Integrable g area) :
    ∀ᵐ x : Torus ∂volume, ∀ᵐ y ∂volume,
      Tendsto (Closure.discrepancy (deviation g) (x,y)) atTop (𝓝 0) := by
  filter_upwards [ae_ae_of_ae_prod (almost m i),sections i,Period.torus] with x a b c
  filter_upwards [a,show ∀ᵐ y ∂volume, Averages.Intervals.Law (e x) y from c]
    with y u v using u ⟨v,b⟩

end SliceOscillations.Transfer.IntegralMarks
