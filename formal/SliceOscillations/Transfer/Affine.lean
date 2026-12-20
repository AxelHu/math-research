import SliceOscillations.Transfer.Positive
import SliceOscillations.Branches
import SliceOscillations.Rotation

/-! Every inverse word acts on angle and offset. These affine maps
are nonsingular on the whole product, including offsets outside the
projected support. Their Jacobian does not depend on the angle. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Affine

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

abbrev Space := Torus × ℝ
abbrev area : Measure Space := (volume : Measure Torus).prod volume

def turn (a : Torus) (n : ℕ) := a + n • Rotation.shift

def takeWord {n : ℕ} (w : Word n) (z : Space) : Space :=
  (turn z.1 n, Branches.inverse (e z.1) w z.2)

variable {n k : ℕ}

theorem continuous_word (w : Word n) : Continuous (takeWord w) := by
  have a : Continuous (fun z : Space => (e z.1 : ℂ)) :=
    continuous_subtype_val.comp (e.continuous.comp continuous_fst)
  exact (continuous_fst.add continuous_const).prodMk
    (continuous_const.mul (continuous_snd.sub (Complex.continuous_re.comp (a.mul continuous_const))))

theorem empty (w : Word 0) (z : Space) : takeWord w z = z := by
  simp [takeWord,turn,Branches.inverse,GPWords.scale,System.wordMap,project]

theorem append (w : Word k) (u : Word n) (z : Space) :
    takeWord (Fin.append w u) z = takeWord u (takeWord w z) := by
  apply Prod.ext
  · simp [takeWord,turn,add_nsmul,add_assoc]
  change Branches.inverse (e z.1) (Fin.append w u) z.2 =
    Branches.inverse (e (z.1 + k • Rotation.shift)) u (Branches.inverse (e z.1) w z.2)
  rw [Rotation.step,Branches.inverse,Branches.concatenate,project_affine,
    GPWords.scale_add,Branches.inverse,Branches.inverse,branch,radius]
  field_simp [(GPWords.scale_pos k).ne']
  ring

theorem change_variables (w : Word n) :
    area.map (takeWord w) = ENNReal.ofReal (radius n) • area := by
  ext A m
  have a : MeasurableSet (takeWord w ⁻¹' A) := (continuous_word w).measurable m
  have mp : MeasurePreserving (fun x : Torus => turn x n) volume volume :=
    measurePreserving_add_right volume (n • Rotation.shift)
  have h (x : Torus) : volume (Prod.mk x ⁻¹' (takeWord w ⁻¹' A)) =
      ENNReal.ofReal (radius n) * volume (Prod.mk (turn x n) ⁻¹' A) := by
    change volume (Branches.inverse (e x) w ⁻¹' (Prod.mk (turn x n) ⁻¹' A)) = _
    rw [← Measure.map_apply (continuous_inverse (e x) w).measurable
      (measurable_prodMk_left m),inverse_law,Measure.smul_apply,smul_eq_mul]
  unfold area
  rw [Measure.map_apply (continuous_word w).measurable m,Measure.prod_apply a,
    Measure.smul_apply,smul_eq_mul,Measure.prod_apply m]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    mp.lintegral_comp (measurable_measure_prodMk_left m)]

theorem integrable_word (w : Word n) {g : Space → ℝ} (ig : Integrable g area) :
    Integrable (fun z => g (takeWord w z)) area := by
  have h : Integrable g (area.map (takeWord w)) := by
    rw [change_variables]
    exact ig.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_measurable (continuous_word w).measurable

theorem integral_word (w : Word n) {g : Space → ℝ} (mg : Measurable g) :
    (∫ z, g (takeWord w z) ∂area) = radius n * ∫ z, g z ∂area := by
  rw [← integral_map (continuous_word w).measurable.aemeasurable mg.aestronglyMeasurable,
    change_variables,integral_smul_measure,ENNReal.toReal_ofReal (rad_pos n).le,smul_eq_mul]

end SliceOscillations.Transfer.Affine
