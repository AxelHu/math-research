import SliceOscillations.Averages.Majorant

/-! Removing a function constant on level-n cylinders leaves a small
absolute potential even though the original kernel is singular. -/

noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Cancellation

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Shells Majorant

def kernel (x y : Stream) := (dist (tiny.code x) (tiny.code y))⁻¹

def constant {n : ℕ} (w : Word n) (y : Stream) :=
  if w = addr n y then 0 else kernel (fill w) y

def correction (n : ℕ) (x y : Stream) := constant (addr n x) y

theorem separation {x y : Stream} {k : ℕ} (h : x ∈ together k y) (d : x k ≠ y k) :
    (2 * (125:ℝ)^k)⁻¹ ≤ dist (tiny.code x) (tiny.code y) := by
  have g : 1/2 ≤ dist (tiny.code (GPProjectedCylinders.drop k x))
      (tiny.code (GPProjectedCylinders.drop k y)) := by
    rw [tiny.shift (GPProjectedCylinders.drop k x),tiny.shift (GPProjectedCylinders.drop k y)]
    have diff : GPProjectedCylinders.drop k x 0 ≠ GPProjectedCylinders.drop k y 0 := by
      simpa only [GPProjectedCylinders.drop,add_zero] using d
    exact tiny.first_gap tiny_spaced diff (mem_range_self _) (mem_range_self _)
  rw [word (addr k y) x h,word (addr k y) y (fun _ => rfl),tiny.word_sim,
    mul_inv,← inv_pow,mul_comm (2:ℝ)⁻¹,← one_div (2:ℝ)]
  exact mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (125:ℝ)⁻¹^k)

theorem upper {x y : Stream} {k : ℕ} (h : x ∈ together k y) (d : x k ≠ y k) :
    kernel x y ≤ 2 * (125:ℝ)^k := by
  have a := separation h d
  have b := one_div_le_one_div_of_le (by positivity) a
  simpa only [one_div,inv_inv] using b

theorem replacement (n : ℕ) (x : Stream) :
    dist (tiny.code x) (tiny.code (fill (addr n x))) ≤ 25 / (125:ℝ)^n := by
  have h : fill (addr n x) ∈ symbolic (addr n x) := by
    intro i
    simp [fill,i.isLt]
  rw [div_eq_mul_inv]
  exact RepresentativeCells.distance (prefix_mem (addr n x) x (fun _ => rfl))
    (prefix_mem (addr n x) _ h)

theorem reciprocal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a⁻¹-b⁻¹| = |a-b| * a⁻¹ * b⁻¹ := by
  have eq : a⁻¹-b⁻¹ = (b-a) * a⁻¹ * b⁻¹ := by
    field_simp
  rw [eq,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr ha),abs_of_pos (inv_pos.mpr hb),
    abs_sub_comm]

theorem before {x y : Stream} {k n : ℕ} (h : x ∈ together k y) (d : x k ≠ y k)
    (kn : k < n) :
    |kernel x y - correction n x y| ≤ cap n k := by
  have neq : addr n x ≠ addr n y := fun e => d (congrFun e ⟨k,kn⟩)
  let z := fill (addr n x)
  have eq (j : ℕ) (hj : j < n) : z j = x j := by simp [z,fill,hj,addr]
  have hz : z ∈ together k y := fun i => (eq _ (i.isLt.trans kn)).trans (h i)
  have dz : z k ≠ y k := fun a => d ((eq k kn).symm.trans a)
  have a := lt_of_lt_of_le (by positivity : (0:ℝ) < _) (separation h d)
  have b := lt_of_lt_of_le (by positivity : (0:ℝ) < _) (separation hz dz)
  have small : |dist (tiny.code x) (tiny.code y) - dist (tiny.code z) (tiny.code y)|
      ≤ 25 / (125:ℝ)^n := (abs_dist_sub_le _ _ _).trans (replacement n x)
  rw [correction,constant,if_neg neq,cap,if_pos kn]
  unfold kernel
  rw [reciprocal a b]
  refine le_trans (mul_le_mul (mul_le_mul small (upper h d) (by positivity)
    (by positivity)) (upper hz dz) (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem disagreement {x y : Stream} (ne : x ≠ y) :
    ∃ k : ℕ, x ∈ together k y ∧ x k ≠ y k := by
  have e : ∃ k, x k ≠ y k := Function.ne_iff.mp ne
  refine ⟨Nat.find e,fun i => ?_,Nat.find_spec e⟩
  exact not_ne_iff.mp (Nat.find_min e i.isLt)

theorem pointwise (n : ℕ) (x y : Stream) :
    |kernel x y - correction n x y| ≤ potential n y x := by
  by_cases ne : x = y
  · subst x
    rw [correction,constant,if_pos rfl,kernel,dist_self,inv_zero,sub_zero,abs_zero]
    exact tsum_nonneg fun k => Majorant.positive n y k y
  obtain ⟨k,h,d⟩ := disagreement ne
  refine le_trans ?_ (dominates n h d)
  by_cases kn : k < n
  · exact before h d kn
  have eq : addr n x = addr n y :=
    funext fun i => h ⟨i,i.isLt.trans_le (le_of_not_gt kn)⟩
  rw [correction,constant,if_pos eq,sub_zero,cap,if_neg kn,
    abs_of_nonneg (by unfold kernel;positivity)]
  exact upper h d

end SliceOscillations.Averages.Cancellation
