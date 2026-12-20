import SliceOscillations.Transfer.Words
import SliceOscillations.Transfer.Hopf

/-! Section lengths and centering at a fixed unit interval. Transporting
the centering term is exact even when the angular factor oscillates. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Sections

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Hopf

def width (A : Set Space) (x : Torus) := volume.real (Prod.mk x ⁻¹' A)

def strip (J : Set ℝ) : Set Space := univ ×ˢ J

def ref := strip (Icc 0 1)

def liftMark (a : Torus → ℝ) (z : Space) := a z.1 * ind (Icc (0:ℝ) 1) z.2

def D (A : Set Space) (n : ℕ) (z : Space) :=
  S n (ind A) z - width A (turn z.1 n) * S n (ind ref) z

variable {A B : Set Space}

theorem width_meas (m : MeasurableSet A) : Measurable (width A) :=
  (measurable_measure_prodMk_left m (ν := (volume : Measure ℝ))).ennreal_toReal

theorem slice_integral (m : MeasurableSet A) (x : Torus) :
    (∫ y, ind A (x,y) ∂volume) = width A x := by
  have eq : (fun y => ind A (x,y)) = ind (Prod.mk x ⁻¹' A) := by
    funext y
    rfl
  exact (congrArg (fun g => ∫ y, g y ∂volume) eq).trans (cost (measurable_prodMk_left m))

theorem width_integrable (m : MeasurableSet A) (f : area A ≠ ∞) :
    Integrable (width A) volume := by
  have h := (integrable_ind m f).integral_prod_left
  simp_rw [slice_integral m] at h
  exact h

theorem width_integral (m : MeasurableSet A) (f : area A ≠ ∞) :
    (∫ x, width A x ∂volume) = area.real A := by
  have h := integral_prod _ (integrable_ind m f)
  simp_rw [slice_integral m] at h
  exact h.symm.trans (cost m)

theorem integrable_lift (m : MeasurableSet A) (f : area A ≠ ∞) :
    Integrable (liftMark (width A)) area :=
  (width_integrable m f).mul_prod (integrable_ind measurableSet_Icc measure_Icc_lt_top.ne)

theorem integral_lift (m : MeasurableSet A) (f : area A ≠ ∞) :
    (∫ z, liftMark (width A) z ∂area) = area.real A := by
  unfold liftMark area
  rw [integral_prod_mul,width_integral m f,cost measurableSet_Icc,
    Real.volume_real_Icc_of_le (by norm_num : (0:ℝ) ≤ 1),sub_zero,mul_one]

theorem section_finite (c : IsCompact A) (x : Torus) : volume (Prod.mk x ⁻¹' A) ≠ ∞ := by
  have inc : Prod.mk x ⁻¹' A ⊆ Prod.snd '' A := fun y h => ⟨(x,y),h,rfl⟩
  exact ne_top_of_le_ne_top (c.image continuous_snd).measure_lt_top.ne (measure_mono inc)

theorem diff (sub : A ⊆ B) (m : MeasurableSet A) (b : IsCompact B) (x : Torus) :
    width (B \ A) x = width B x - width A x := by
  unfold width
  rw [preimage_diff]
  exact measureReal_diff (preimage_mono sub) (measurable_prodMk_left m) (section_finite b x)

theorem lift_exact (a : Torus → ℝ) (n : ℕ) (z : Space) :
    S n (liftMark a) z = a (turn z.1 n) * S n (ind ref) z := by
  rw [formula,formula,mul_left_comm,Finset.mul_sum (a := a (turn z.1 n))]
  simp only [liftMark,takeWord,ind,ref,strip,Set.indicator,mem_prod,mem_univ,true_and]

end SliceOscillations.Transfer.Sections
