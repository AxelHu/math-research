import SliceOscillations.Averages.Majorant

/-! The tail mark has conditional mean zero on every prefix.
This uses the independent suffix law for the actual code space. -/

noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Centred

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Majorant

def Mark (h : Stream → ℝ) : Prop :=
  Measurable h ∧ (∀ x, |h x| ≤ 1) ∧ ∫ x, h x ∂p = 0

def suffix (n : ℕ) (h : Stream → ℝ) (x : Stream) := h (GPProjectedCylinders.drop n x)

theorem integrable {h : Stream → ℝ} (m : Mark h) (n : ℕ) : Integrable (suffix n h) p := by
  refine (integrable_const (1:ℝ)).mono'
    (m.1.comp (GPProjectedCylinders.drop_meas n)).aestronglyMeasurable ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs]
  exact m.2.1 _

theorem zero {h : Stream → ℝ} (m : Mark h) {n : ℕ} (w : Word n) :
    ∫ x in symbolic w, suffix n h x ∂p = 0 := by
  let q := ProbabilityTheory.cond p (symbolic w)
  have pos : p (symbolic w) ≠ 0 := by
    rw [Majorant.p,GaussianPins.mass]
    exact pow_ne_zero _ (by simp)
  have tail : q.map (GPProjectedCylinders.drop n) = p :=
    IndependentSuffix.iid_drop_conditioned (GaussianPins.symbol 169) n w pos
  have a : ∫ x, suffix n h x ∂q = 0 := by
    unfold suffix
    rw [← integral_map (GPProjectedCylinders.drop_meas n).aemeasurable
      m.1.aestronglyMeasurable,tail,m.2.2]
  unfold q ProbabilityTheory.cond at a
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv] at a
  have pr := ENNReal.toReal_pos pos (measure_ne_top p (symbolic w))
  exact (mul_eq_zero.mp a).resolve_left (inv_ne_zero pr.ne')

theorem prefix_integral {h : Stream → ℝ} (m : Mark h) {n : ℕ} (b : Word n → ℝ) :
    Integrable (fun x => b (addr n x) * suffix n h x) p ∧
    (∫ x, b (addr n x) * suffix n h x ∂p) = 0 := by
  let g (w : Word n) := (symbolic w).indicator (fun x => b w * suffix n h x)
  have eq : (fun x => b (addr n x) * suffix n h x) = fun x => ∑ w, g w x := by
    funext x
    symm
    rw [Finset.sum_eq_single_of_mem (addr n x) (Finset.mem_univ _)]
    · have here : x ∈ symbolic (addr n x) := fun _ => rfl
      exact Set.indicator_of_mem here _
    intro w _ ne
    have no : x ∉ symbolic w := fun hw => ne (funext fun i => (hw i).symm)
    exact Set.indicator_of_notMem no _
  have int (w : Word n) : Integrable (g w) p :=
    ((integrable m n).const_mul (b w)).indicator (symbolic_meas w)
  change Integrable (fun x => b (addr n x) * suffix n h x) p ∧
    (∫ x, (fun z => b (addr n z) * suffix n h z) x ∂p) = 0
  rw [eq]
  refine ⟨integrable_finset_sum _ (fun w _ => int w),?_⟩
  rw [integral_finset_sum _ (fun w _ => int w)]
  refine Finset.sum_eq_zero fun w _ => ?_
  unfold g
  rw [integral_indicator (symbolic_meas _),integral_const_mul,zero m,mul_zero]

end SliceOscillations.Averages.Centred
