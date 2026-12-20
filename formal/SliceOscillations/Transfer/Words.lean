import SliceOscillations.Transfer.Affine

/-! The transfer powers are the same finite sums that count the inverse
offsets. Each word has factor 125^{-n} in the change of variables and
weight (125/169)^n in the sum. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Words

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Affine Positive

def S : Family Space := fun n =>
  { toFun := fun g z => (125/169:ℝ)^n * ∑ w : Word n, g (takeWord w z)
    map_add' := by
      intro f g
      funext z
      simp only [Pi.add_apply,Finset.sum_add_distrib,mul_add]
    map_smul' := by
      intro c g
      funext z
      simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,← Finset.mul_sum]
      ring }

theorem formula (n : ℕ) (g : Space → ℝ) (z : Space) :
    S n g z = (125/169:ℝ)^n * ∑ w : Word n, g (takeWord w z) := rfl

theorem initial (g : Space → ℝ) : S 0 g = g := by
  funext z
  simp only [formula,Affine.empty,Finset.sum_const,Finset.card_univ,GPWords.size,
    pow_zero,one_nsmul,one_mul]

theorem compose (k n : ℕ) (g : Space → ℝ) : S k (S n g) = S (k+n) g := by
  funext z
  have split (f : Word (k+n) → ℝ) :
      (∑ a, f a) = ∑ w : Word k, ∑ u : Word n, f (Fin.append w u) := by
    rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Letter) k n) f,Fintype.sum_prod_type]
    rfl
  rw [formula,formula,split,pow_add,mul_assoc,Finset.mul_sum (a := (125/169:ℝ)^n)]
  simp only [formula,Affine.append]

theorem monotone (n : ℕ) : Monotone (S n) := by
  intro f g h z
  rw [formula,formula]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => h (takeWord w z)) (by positivity)

theorem maps (n : ℕ) {g : Space → ℝ} (ig : Integrable g area) : Integrable (S n g) area :=
  (integrable_finset_sum Finset.univ (fun w _ => integrable_word (n := n) w ig)).const_mul _

theorem measurable (n : ℕ) {g : Space → ℝ} (mg : Measurable g) : Measurable (S n g) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ
    (fun w _ => mg.comp (continuous_word (n := n) w).measurable))

theorem mass (n : ℕ) {g : Space → ℝ} (mg : Measurable g) (ig : Integrable g area) :
    (∫ z, S n g z ∂area) = ∫ z, g z ∂area := by
  simp only [formula]
  rw [integral_const_mul,integral_finset_sum _ (fun w _ => integrable_word w ig)]
  simp only [integral_word _ mg,Finset.sum_const,Finset.card_univ,GPWords.size,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,radius,GPWords.scale]
  rw [div_pow]
  field_simp

theorem conservative : Conservative area S := by
  refine ⟨initial,?_,monotone,fun n _ => measurable n,fun n _ _ => maps n,
    mass 1⟩
  intro n g
  rw [compose,add_comm]

end SliceOscillations.Transfer.Words
