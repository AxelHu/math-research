import WeightedSpectrum.AffineCounterexample
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Analytic.Constructions

/-! Conjugation to [0,1], the interval used for the pressure formula.
The translation coordinate is halved, so the same labels still encode
equality of products and give the exact derivative of each product. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
open Filter Set Letter
open scoped Topology
variable (S : System)

def branch (e : Letter) (x : ℝ) : ℝ := S.letter e (2*x) / 2

def unitAct (w : Word) (x : ℝ) : ℝ := S.act w (2*x) / 2

def unitCode (z : S.Address) : ℝ := S.code z / 2

theorem unitAct_nil (x : ℝ) : S.unitAct [] x = x := by
  rw [unitAct, act_nil]
  ring

theorem unitAct_cons (e : Letter) (w : Word) (x : ℝ) :
    S.unitAct (e :: w) x = S.branch e (S.unitAct w x) := by
  simp only [unitAct, act_cons, branch, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

theorem unitAct_label (w : Word) :
    S.unitAct w = fun x : ℝ => (S.output w).2 / 2 + (S.output w).1 * x := by
  ext x
  rw [unitAct, act_affine]
  simp only [output]
  ring

theorem unitAct_derivative (w : Word) (x : ℝ) :
    HasDerivAt (S.unitAct w) (S.output w).1 x := by
  rw [unitAct_label]
  simpa only [mul_one] using
    (((hasDerivAt_id' x).const_mul (S.output w).1).const_add ((S.output w).2/2))

theorem branch_formula (e : Letter) :
    S.branch e = fun x : ℝ => S.letter e 0 / 2 + S.factor e * x := by
  ext x
  cases e <;> simp only [branch, letter, factor, highRatio, lowRatio] <;> ring

theorem branch_derivative (e : Letter) (x : ℝ) : HasDerivAt (S.branch e) (S.factor e) x := by
  rw [branch_formula]
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (S.factor e)).const_add (S.letter e 0/2))

theorem branch_analytic (e : Letter) (x : ℝ) : AnalyticAt ℝ (S.branch e) x := by
  rw [branch_formula]
  exact (analyticAt_const (v := S.letter e 0/2)).add
    ((analyticAt_const (v := S.factor e)).mul analyticAt_id)

theorem branch_rational (e : Letter) :
    ∃ u v : ℚ, S.branch e = fun x : ℝ => (u : ℝ) + (v : ℝ) * x := by
  rw [branch_formula]
  cases e with
  | high j =>
    exact ⟨j/(S.b : ℚ)/2, S.a/(S.b : ℚ), by simp [highRatio]⟩
  | low i =>
    exact ⟨i/(S.a : ℚ)/2, 1/(S.a : ℚ), by simp [lowRatio]⟩

theorem branch_stable {e : Letter} (he : e ∈ S.alphabet) :
    MapsTo (S.branch e) (Icc 0 1) (Icc 0 1) := by
  rintro x ⟨h₀,h₁⟩
  have hx : 2*x ∈ Icc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  obtain ⟨ha,hb⟩ := S.letter_range (S.mem_alphabet.mp he) hx
  exact ⟨div_nonneg ha (by norm_num), (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by rw [one_mul]; exact hb)⟩

theorem unit_product_iff (w v : Word) :
    S.output w = S.output v ↔ EqOn (S.unitAct w) (S.unitAct v) (Icc 0 1) := by
  constructor
  · intro h
    rw [unitAct_label, unitAct_label, h]
    exact Set.eqOn_refl _ _
  · intro h
    refine S.output_eq_iff.mpr ?_
    rintro x ⟨h₀,h₂⟩
    have he := h (show x/2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    rw [unitAct, unitAct, mul_div_cancel₀ x (by norm_num : (2 : ℝ) ≠ 0)] at he
    linarith only [he]

theorem unit_limit (z : S.Address) :
    Tendsto (fun n => S.unitAct (S.block n z) 0) atTop (𝓝 (S.unitCode z)) := by
  refine (S.endpoint_limit z |>.div_const 2).congr ?_
  intro n
  rw [unitAct, mul_zero, endpoint_word]
  rfl

theorem unit_range (z : S.Address) : S.unitCode z ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀,h₂⟩ := S.code_range z
  unfold unitCode
  exact ⟨by linarith, by linarith⟩

end WeightedSpectrum.Affine.System
