module
public import SquareRepair.Observation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Affinity, product laws and independent observations

The source law is allowed an arbitrary independent additive background,
so neither the source nor the target observations need exhaust all slots.
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

variable {Ω I J B K : Type*} [Fintype Ω] [Fintype I] [Fintype J] [Fintype B]

def affinity (μ ν : Ω → ℝ) := ∑ x, Real.sqrt (μ x * ν x)

theorem weighted_cs (μ ν w : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (hw : ∀ x, 0 < w x) :
    (affinity μ ν) ^ 2 ≤ (∑ x, μ x * (w x)⁻¹) * (∑ x, ν x * w x) := by
  have hm (x : Ω) := mul_nonneg (hμ x) (inv_pos.mpr (hw x)).le
  have hn (x : Ω) := mul_nonneg (hν x) (hw x).le
  have he (x : Ω) : Real.sqrt (μ x * ν x) =
      Real.sqrt (μ x * (w x)⁻¹) * Real.sqrt (ν x * w x) := by
    rw [← Real.sqrt_mul (hm x), mul_mul_mul_comm, inv_mul_cancel₀ (hw x).ne', mul_one]
  simp only [affinity, he]
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun x => Real.sqrt (μ x * (w x)⁻¹)) (fun x => Real.sqrt (ν x * w x))
  simpa only [fun x => Real.sq_sqrt (hm x), fun x => Real.sq_sqrt (hn x)] using h

variable [Field K] [DecidableEq K] [DecidableEq J]
    {Y : J → Type*} [∀ j, Fintype (Y j)]

omit [Field K] in
lemma direct_test (z y : K) :
    (test z y)⁻¹ = 1 + (if y ≠ z then 1 else 0) := by
  unfold test
  by_cases h : y = z <;> simp [h]
  norm_num

omit [Field K] in
lemma direct_moment (q : (j : J) → Y j → K) (P : (j : J) → Y j → ℝ)
    (p : J → ℝ) (z : J → K)
    (hp : ∀ j y, 0 ≤ P j y) (hP : ∀ j, ∑ y, P j y = 1)
    (hm : ∀ j, (∑ y, if q j y ≠ z j then P j y else 0) ≤ p j) :
    (∑ y : (j : J) → Y j, (∏ j, P j (y j)) * (pointTest z (fun j => q j (y j)))⁻¹)
      ≤ ∏ j, (1 + p j) := by
  simp only [pointTest, ← prod_inv_distrib, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : J) (y : Y j) => P j y * (test (z j) (q j y))⁻¹)]
  refine prod_le_prod₀ ?_ ?_
  · exact fun j _ => sum_nonneg fun y _ =>
      mul_nonneg (hp j y) (inv_pos.mpr (test_pos _ _)).le
  intro j _
  simp only [direct_test, mul_add, mul_one, mul_ite, mul_zero, sum_add_distrib, hP]
  exact add_le_add_right (hm j) _

variable [DecidableEq I] {X : I → Type*} [∀ i, Fintype (X i)]

/-- One minor, with arbitrary independent additive background and
possibly different sets of row and column slots. -/
theorem minor_affinity (μ ν : Ω → ℝ) (r : Ω → J → K) (z : J → K)
    (P : (j : J) → Y j → ℝ) (q : (j : J) → Y j → K) (p : J → ℝ)
    (Q : (i : I) → X i → ℝ) (f : (i : I) → X i → J → K)
    (u v : (i : I) → X i) (s : I → ℝ)
    (w : B → ℝ) (d : B → J → K)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x)
    (hP : ∀ j y, 0 ≤ P j y) (hP1 : ∀ j, ∑ y, P j y = 1)
    (hQ : ∀ i y, 0 ≤ Q i y) (hQ1 : ∀ i, ∑ y, Q i y = 1)
    (hw : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b = 1)
    (hrow : ∀ H : (J → K) → ℝ, (∑ x, μ x * H (r x)) =
      ∑ y : (j : J) → Y j, (∏ j, P j (y j)) * H (fun j => q j (y j)))
    (hcol : ∀ H : (J → K) → ℝ, (∑ x, ν x * H (r x)) =
      ∑ b, w b * ∑ y : (i : I) → X i, (∏ i, Q i (y i)) * H (d b + ∑ i, f i (y i)))
    (hm : ∀ j, (∑ y, if q j y ≠ z j then P j y else 0) ≤ p j)
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ Q i (u i))
    (hv : ∀ i, s i ≤ Q i (v i)) (hne : ∀ i, u i ≠ v i)
    (hinj : Function.Injective (slope f u v)) :
    (affinity μ ν) ^ 2 ≤ (∏ j, (1 + p j)) * ∏ i, (1 - s i / 2) := by
  have hpos (x : Ω) : 0 < pointTest z (r x) := prod_pos fun j _ => test_pos _ _
  have hlo := weighted_cs μ ν _ hμ hν hpos
  have h1 : (∑ x, μ x * (pointTest z (r x))⁻¹) ≤ ∏ j, (1 + p j) := by
    rw [hrow (fun a => (pointTest z a)⁻¹)]
    exact direct_moment q P p z hP hP1 hm
  have h2 : (∑ x, ν x * pointTest z (r x)) ≤ ∏ i, (1 - s i / 2) := by
    rw [hcol (pointTest z)]
    calc
      _ ≤ ∑ b, w b * ∏ i, (1 - s i / 2) := by
        refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hw b)
        simp only [test_translate]
        exact product_moment f u v hinj s Q (z - d b) hQ hQ1 hs hu hv hne
      _ = _ := by rw [← sum_mul, hw1, one_mul]
  exact hlo.trans (mul_le_mul h1 h2
    (sum_nonneg fun x _ => mul_nonneg (hν x) (hpos x).le)
    ((sum_nonneg fun x _ => mul_nonneg (hμ x) (inv_pos.mpr (hpos x)).le).trans h1))

omit [DecidableEq J] [DecidableEq I] in
/-- An additive budget when row errors and column masses are different
across sites. The overlap need only be bounded from below. -/
theorem deficit {Z : ℝ} (p : J → ℝ) (s : I → ℝ) (hZ : 0 < Z)
    (hp : ∀ j, 0 ≤ p j) (hs : ∀ i, s i ≤ 2)
    (h : Z ^ 2 ≤ (∏ j, (1 + p j)) * ∏ i, (1 - s i / 2)) :
    (∑ i, s i / 2) - (∑ j, p j) ≤ -2 * Real.log Z := by
  have h1 : (∏ j, (1 + p j)) ≤ Real.exp (∑ j, p j) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (hp j)) ?_
    intro j _
    rw [add_comm]
    exact Real.add_one_le_exp _
  have h2 : (∏ i, (1 - s i / 2)) ≤ Real.exp (∑ i, -(s i / 2)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => by linarith [hs i]) ?_
    intro i _
    rw [sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  have h3 := h.trans (mul_le_mul h1 h2 (prod_nonneg fun i _ => by linarith [hs i])
    (Real.exp_pos _).le)
  rw [← Real.exp_add, sum_neg_distrib] at h3
  have h4 := Real.log_le_log (pow_pos hZ 2) h3
  rw [Real.log_pow, Real.log_exp] at h4
  norm_num at h4
  linarith

end
end PhasePrices.SquareRepair
