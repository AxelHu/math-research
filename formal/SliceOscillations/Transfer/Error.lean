import SliceOscillations.Transfer.Sections

/-! Area pays for both terms in the centered error. The loss for a
measurable difference set of area δ is exactly 2δ in the majorant. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Error

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Words Hopf Sections

def majorant (E : Set Space) := ind E + liftMark (width E)

variable {A B E : Set Space}

theorem measurable (m : MeasurableSet E) : Measurable (majorant E) :=
  (marked m).add (((width_meas m).comp measurable_fst).mul
    ((marked measurableSet_Icc).comp measurable_snd))

theorem integrable (m : MeasurableSet E) (f : area E ≠ ∞) :
    Integrable (majorant E) area :=
  (integrable_ind m f).add (integrable_lift m f)

theorem integral (m : MeasurableSet E) (f : area E ≠ ∞) :
    (∫ z, majorant E z ∂area) = 2 * area.real E := by
  simp only [majorant,Pi.add_apply]
  rw [integral_add (integrable_ind m f) (integrable_lift m f),cost m,integral_lift m f,two_mul (area.real E)]

theorem ind_pos {X : Type*} (U : Set X) : 0 ≤ ind U :=
  fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem lift_pos (E : Set Space) : 0 ≤ liftMark (width E) :=
  fun z => mul_nonneg measureReal_nonneg (ind_pos _ z.2)

theorem nonneg (E : Set Space) : 0 ≤ majorant E := add_nonneg (ind_pos E) (lift_pos E)

theorem positive (n : ℕ) {g : Space → ℝ} (p : 0 ≤ g) : 0 ≤ S n g :=
  (map_zero (S n)).symm.trans_le (Words.monotone n p)

theorem decompose (sub : A ⊆ B) (a : IsCompact A) (b : IsCompact B) (n : ℕ) (z : Space) :
    D B n z = D A n z + D (B \ A) n z := by
  have i : ind B = ind A + ind (B \ A) := by
    funext z
    by_cases ha : z ∈ A
    · simp [ind,ha,sub ha]
    rw [Pi.add_apply,ind,ind,ind,Set.indicator_of_notMem ha,zero_add]
    by_cases hb : z ∈ B
    · rw [Set.indicator_of_mem hb,Set.indicator_of_mem (show z ∈ B \ A from ⟨hb,ha⟩)]
    rw [Set.indicator_of_notMem hb,Set.indicator_of_notMem
      (show z ∉ B \ A from fun h => hb h.1)]
  unfold D
  rw [i,map_add,Pi.add_apply,Sections.diff sub a.measurableSet b]
  ring

theorem bound (E : Set Space) (n : ℕ) (z : Space) : |D E n z| ≤ S n (majorant E) z := by
  have h : 0 ≤ S n (ind E) z := positive n (ind_pos E) z
  have k : 0 ≤ S n (liftMark (width E)) z := positive n (lift_pos E) z
  rw [lift_exact] at k
  rw [majorant,map_add,Pi.add_apply,lift_exact,D]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h,abs_of_nonneg k])

theorem compare (sub : A ⊆ B) (a : IsCompact A) (b : IsCompact B) (n : ℕ) (z : Space) :
    |D A n z| ≤ |D B n z| + S n (majorant (B \ A)) z := by
  have i := abs_sub (D B n z) (D (B \ A) n z)
  rw [decompose sub a b n z,add_sub_cancel_right,← decompose sub a b n z] at i
  exact i.trans (add_le_add_right (bound _ n z) _)

end SliceOscillations.Transfer.Error
