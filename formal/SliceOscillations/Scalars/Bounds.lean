import SliceOscillations.Scalars.Atoms

/-! Every weak limit of the retained clouds projects to a measure
dominated by Lebesgue measure. Finite mesh covers allow arbitrary compact tests. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Bounds

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Transfer.Affine Averages Averages.Mesh Atoms

def output (μ : FiniteMeasure Space) : Measure ℝ := (μ : Measure Space).map Prod.snd

instance finite_output (μ : FiniteMeasure Space) : IsFiniteMeasure (output μ) :=
  by unfold output; infer_instance

def selected (z : Space) (n : ℕ) (A : Set ℝ) : Finset (Word n) := by
  classical
  exact (hit (e z.1) z.2 univ n).filter fun w => OffsetCount.address (e z.1) z.2 w ∈ A

theorem eval (z : Space) (n : ℕ) {A : Set ℝ} (m : MeasurableSet A) :
    output (cloud z n) A = ENNReal.ofReal (cost z n * (selected z n A).card) := by
  classical
  rw [output,Measure.map_apply measurable_snd m,Atoms.formula,
    ENNReal.ofReal_mul (nonnegative z n),ENNReal.ofReal_natCast]
  simp only [Measure.dirac_apply' _ (measurable_snd m),indicator,mem_preimage,takeWord,
    Transfer.Tests.inverse,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Pi.one_apply,mul_one]
  rfl

theorem cover {z : Space} {n : ℕ} {A : Set ℝ} (m : MeasurableSet A)
    {h : ℝ} {F : Finset ℤ} (sub : A ⊆ ⋃ i ∈ F, block h i) :
    output (cloud z n) A ≤ ENNReal.ofReal
      (Along.scan (e z.1) z.2 h F n / Offsets.density (e z.1) z.2) := by
  classical
  let W (i : ℤ) := OffsetCount.selected (e z.1) z.2 ((node h i + node h (i+1))/2)
    ((node h (i+1) - node h i)/2) n
  have a : selected z n A ⊆ F.biUnion W := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub (Finset.mem_filter.mp hw).2)
    obtain ⟨hi',d⟩ := mem_iUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨i,hi',Offsets.selected_iff.mpr d⟩
  have b : ((selected z n A).card : ℝ) ≤ ∑ i ∈ F, ((W i).card:ℝ) := by
    exact_mod_cast ((Finset.card_le_card a).trans Finset.card_biUnion_le)
  rw [eval _ _ m]
  unfold Along.scan Offsets.interval OffsetCount.mass
  rw [← Finset.mul_sum,← div_mul_eq_mul_div]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left b (nonnegative z n))

theorem le_volume {z : Space} (a : Visits.LocalControl.Admissible (e z.1) z.2)
    {μ : FiniteMeasure Space} {s : ℕ → ℕ} (t : Tendsto s Weak.along atTop)
    (u : Tendsto (fun j => cloud z (s j)) Weak.along (𝓝 μ)) :
    output μ ≤ volume := by
  refine Measure.le_iff.mpr fun A m => ?_
  rw [m.measure_eq_iSup_isCompact (output μ)]
  refine iSup_le fun S => iSup_le fun sub => iSup_le fun c => ?_
  refine le_trans ?_ (measure_mono sub)
  refine le_of_forall_gt_imp_ge_of_dense fun δ big => ?_
  obtain ⟨U,d,o,small⟩ := S.exists_isOpen_lt_of_lt δ (μ := volume) big
  obtain ⟨h,F,G,hh,go,ng,b,inside⟩ := Mesh.cover c o d
  have fin : volume U ≠ ∞ := (small.trans_le le_top).ne
  have r := ((Along.scan_limit a.2 hh F).comp t).div_const (Offsets.density (e z.1) z.2)
  rw [mul_div_cancel_right₀ _ a.1.ne'] at r
  refine (measure_mono ng).trans ?_
  have l := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ u continuous_snd
  have cmp := Weak.open_bound l go (ENNReal.tendsto_ofReal r)
    (Eventually.of_forall fun _ => cover go.measurableSet b)
  refine cmp.trans ((ENNReal.ofReal_le_ofReal (Mesh.cost hh inside fin)).trans ?_)
  rw [ofReal_measureReal fin]
  exact small.le

end SliceOscillations.Scalars.Bounds
