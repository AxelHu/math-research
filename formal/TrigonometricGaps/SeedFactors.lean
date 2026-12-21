import TrigonometricGaps.SeedAngles
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Factoring the denominator of the terminal polynomial

Pairing the two signs of each angle produces a quadratic factor on the
unit circle. All the linear factors are distinct, so their product divides
the numerator and leaves a quotient of controlled degree.
-/

noncomputable section
open Polynomial Real Set

namespace TrigonometricGaps.Grid.Seed

variable {N k : ℕ}

def cis (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_mul_neg (x : ℝ) : cis x * cis (-x) = 1 := by
  rw [← cis_add, add_neg_cancel]
  simp [cis]

theorem cis_pow (x : ℝ) (n : ℕ) : cis x ^ n = cis ((n : ℝ) * x) := by
  unfold cis
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

theorem cis_sum (x : ℝ) : cis x + cis (-x) = 2 * (cos x : ℂ) := by
  unfold cis
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, cos_neg, sin_neg, Complex.ofReal_neg]
  ring

private theorem pair (x y : ℝ) :
    (cis x + cis y) * (cis x + cis (-y)) =
      2 * cis x * ((cos x + cos y : ℝ) : ℂ) := by
  rw [Complex.ofReal_add]
  linear_combination cis x * cis_sum x + cis x * cis_sum y +
    cis_mul_neg y - cis_mul_neg x

private theorem factor_dvd {ι : Type*} (s : Finset ι) (v : ι → ℂ) (p : ℂ[X])
    (hinj : Set.InjOn v s) (hzero : ∀ i ∈ s, p.eval (v i) = 0) :
    (∏ i ∈ s, (X - C (v i))) ∣ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsub : (s : Set ι) ⊆ ↑(insert i s) := fun _ hj => Finset.mem_insert_of_mem hj
    obtain ⟨q, hq⟩ := ih (hinj.mono hsub) (fun j hj => hzero j (hsub hj))
    have hne : (∏ j ∈ s, (X - C (v j))).eval (v i) ≠ 0 := by
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro j hj
      rw [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr fun he =>
        hi ((hinj (Finset.mem_insert_self _ _) (hsub hj) he).symm ▸ hj)
    have h := hzero i (Finset.mem_insert_self _ _)
    rw [hq, eval_mul] at h
    have hq' : X - C (v i) ∣ q :=
      dvd_iff_isRoot.mpr (IsRoot.def.mpr ((mul_eq_zero.mp h).resolve_left hne))
    obtain ⟨r, hr⟩ := hq'
    refine ⟨r, ?_⟩
    rw [hq, hr, Finset.prod_insert hi, mul_assoc, mul_left_comm]

private def labels (k : ℕ) : Finset (ℕ × Bool) :=
  Finset.range (k + 1) ×ˢ Finset.univ

private def root (N k : ℕ) (p : ℕ × Bool) : ℂ :=
  -cis (if p.2 then angle N k p.1 else -angle N k p.1)

private theorem inj_root (h : k < N) : Set.InjOn (root N k) (labels k) := by
  have hreal (p : ℕ × Bool) : (root N k p).re = -cos (angle N k p.1) := by
    rcases p with ⟨i, b⟩
    cases b <;> simp only [root, Bool.false_eq_true, ↓reduceIte, Complex.neg_re,
      cis, Complex.exp_ofReal_mul_I_re, cos_neg]
  rintro ⟨i, b⟩ hi ⟨j, c⟩ hj he
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hi).1)
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hj).1)
  have he' := congrArg Complex.re he
  rw [hreal, hreal, neg_inj] at he'
  have hij : i = j := (angle_mono N k).injective (strictAntiOn_cos.injOn
    ⟨(angle_pos N k i).le, (angle_lt h hi').le⟩
    ⟨(angle_pos N k j).le, (angle_lt h hj').le⟩ he')
  subst j
  have hs := sin_pos_of_pos_of_lt_pi (angle_pos N k i) (angle_lt h hi')
  have him := congrArg Complex.im he
  cases b <;> cases c <;> try rfl
  all_goals
    simp only [root, Bool.false_eq_true, ↓reduceIte, cis, Complex.neg_im,
      Complex.exp_ofReal_mul_I_im, sin_neg] at him
    linarith

private theorem root_power (N k : ℕ) (p : ℕ × Bool) :
    root N k p ^ len N k = -(sign N k : ℂ) := by
  have hu : cis (angle N k p.1) ^ len N k = -1 := by
    rw [cis_pow, angle, mul_div_cancel₀ _ (length_pos N k).ne']
    rw [show 2 * (p.1 : ℝ) + 1 = ((2 * p.1 + 1 : ℕ) : ℝ) by push_cast; rfl]
    rw [cis, Complex.exp_ofReal_mul_I, cos_nat_mul_pi, sin_nat_mul_pi, pow_succ, pow_mul]
    norm_num
  have hv : cis (-angle N k p.1) ^ len N k = -1 := by
    have he := congrArg (fun z : ℂ => z ^ len N k) (cis_mul_neg (angle N k p.1))
    simp only [mul_pow, hu, one_pow, neg_one_mul] at he
    exact neg_eq_iff_eq_neg.mp he
  unfold root sign
  rw [neg_pow, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  split <;> simp only [hu, hv, mul_neg, mul_one]

private def divisor (N k : ℕ) : ℂ[X] :=
  ∏ p ∈ labels k, (X - C (root N k p))

private theorem divisor_degree (N k : ℕ) : (divisor N k).natDegree = 2 * (k + 1) := by
  unfold divisor
  rw [natDegree_prod _ _ (fun p _ => (monic_X_sub_C (root N k p)).ne_zero)]
  simp [labels, Nat.mul_comm]

private theorem divisor_eval (N k : ℕ) (x : ℝ) :
    (divisor N k).eval (cis x) = (2 * cis x) ^ (k + 1) * (denom N k x : ℂ) := by
  unfold divisor labels
  rw [eval_prod, Finset.prod_product]
  simp only [Fintype.prod_bool, eval_sub, eval_X, eval_C, root, Bool.false_eq_true,
    ↓reduceIte, sub_neg_eq_add, pair, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, denom, Complex.ofReal_prod, mul_pow]

/-- Polynomial division with all multiplicities accounted for. -/
theorem quotient (h : k < N) :
    ∃ H : ℂ[X], H.natDegree < N - k ∧
      ∀ x : ℝ, (2 * cis x) ^ (k + 1) * (denom N k x : ℂ) * H.eval (cis x) =
        cis x ^ len N k + (sign N k : ℂ) := by
  let p : ℂ[X] := X ^ len N k + C (sign N k : ℂ)
  have hp : p ≠ 0 := (monic_X_pow_add_C _ (len_pos N k).ne').ne_zero
  have hdiv : divisor N k ∣ p := by
    apply factor_dvd _ _ _ (inj_root h)
    intro i _
    simp only [p, eval_add, eval_pow, eval_X, eval_C, root_power, neg_add_cancel]
  obtain ⟨H, hH⟩ := hdiv
  have hd : divisor N k ≠ 0 := left_ne_zero_of_mul (hH ▸ hp : divisor N k * H ≠ 0)
  have hh : H ≠ 0 := right_ne_zero_of_mul (hH ▸ hp : divisor N k * H ≠ 0)
  refine ⟨H, ?_, fun x => ?_⟩
  · have hdeg : p.natDegree = len N k := natDegree_X_pow_add_C
    rw [hH, natDegree_mul hd hh, divisor_degree] at hdeg
    unfold len at hdeg
    omega
  · rw [← divisor_eval, ← eval_mul, ← hH]
    simp only [p, eval_add, eval_pow, eval_X, eval_C]

end TrigonometricGaps.Grid.Seed
