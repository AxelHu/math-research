import TrigonometricGaps.SymmetricGridRoots
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Nonnegative grid coefficients for a real arithmetic progression

Rotate the variable by the common phase increment. All but one
linear factor can then be matched, giving a sine recurrence for
adjacent coefficients. Only the interior coefficients need this
recurrence, so the case of step exactly twice the first frequency
does not require division by a vanishing sine.
-/

noncomputable section

open Real Polynomial
open TrigonometricGaps.Mellin

namespace TrigonometricGaps.Progression

private theorem root_add (x y : ℝ) : root (x + y) = root x * root y := by
  unfold root
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem root_pow (x : ℝ) (j : ℕ) : root x ^ j = root ((j : ℝ) * x) := by
  unfold root
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private theorem root_sub (x : ℝ) :
    root x - root (-x) = 2 * Complex.I * (sin x : ℂ) := by
  apply Complex.ext <;>
    simp only [root, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat] <;> ring

private theorem gap (δ : ℝ) (j k : ℕ) :
    root (2 * δ) ^ j - root (2 * δ) ^ k =
      root (((j : ℝ) + k) * δ) * (2 * Complex.I) *
        (sin (((j : ℝ) - k) * δ) : ℂ) := by
  rw [root_pow, root_pow, mul_assoc, ← root_sub, mul_sub, ← root_add, ← root_add]
  congr 2 <;> ring

/-- Negatives of the roots, indexed from zero. -/
private def offset (K : ℕ) (δ : ℝ) (j : ℕ) : ℂ :=
  root ((2 * j - (K : ℝ)) * δ)

private def product (K : ℕ) (δ : ℝ) : ℂ[X] :=
  ∏ j : Fin (K + 1), (X - C (-offset K δ j.val))

private theorem degree (K : ℕ) (δ : ℝ) : (product K δ).natDegree = K + 1 := by
  rw [product, natDegree_finset_prod_X_sub_C_eq_card, Finset.card_fin]

private theorem last_coeff (K : ℕ) (δ : ℝ) : (product K δ).coeff (K + 1) = 1 := by
  have h : (product K δ).Monic := monic_prod_X_sub_C _ _
  have he := h.coeff_natDegree
  rw [degree] at he
  exact he

private theorem first_coeff (K : ℕ) (δ : ℝ) : (product K δ).coeff 0 = 1 := by
  let θ (j : Fin (K + 1)) : ℝ := (2 * j.val - (K : ℝ)) * δ
  have hsum : (∑ j, θ j) = 0 := by
    have he : (∑ j, θ j) = ∑ j, -θ j := by
      refine Fintype.sum_equiv Fin.revPerm θ (fun j => -θ j) ?_
      intro j
      change θ j = -θ j.rev
      have hr : (j.rev.val : ℝ) + j.val = K := by exact_mod_cast Fin.rev_add_cast j
      unfold θ
      rw [← hr]
      ring
    rw [Finset.sum_neg_distrib] at he
    linarith
  rw [coeff_zero_eq_eval_zero, product, eval_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub, neg_neg]
  change (∏ j, Complex.exp ((θ j : ℂ) * Complex.I)) = 1
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum]
  simp

/-- The overlapping factors cancel when the variable is rotated by q. -/
private theorem rotate (K : ℕ) (δ : ℝ) :
    (X + C (offset K δ K)) * (product K δ).comp (C (root (2 * δ)) * X) =
      (C (root (2 * δ) ^ (K + 1)) * X + C (offset K δ K)) * product K δ := by
  let q := root (2 * δ)
  let A : ℂ[X] := ∏ i : Fin K, (X + C (offset K δ i.val))
  have hop (i : ℕ) : offset K δ (i + 1) = q * offset K δ i := by
    unfold offset q
    rw [← root_add]
    congr 1
    push_cast
    ring
  have hlast : C (offset K δ 0) * C q ^ K = C (offset K δ K) := by
    rw [← map_pow, ← map_mul]
    unfold q offset
    rw [root_pow, ← root_add]
    congr 2
    push_cast
    ring
  have hbase : product K δ = A * (X + C (offset K δ K)) := by
    unfold product A
    rw [Fin.prod_univ_castSucc]
    simp only [map_neg, sub_neg_eq_add, Fin.val_castSucc, Fin.val_last]
  have hcomp : (product K δ).comp (C q * X) =
      (C q * X + C (offset K δ 0)) * (C q ^ K * A) := by
    rw [product, prod_comp, Fin.prod_univ_succ]
    simp only [map_neg, sub_neg_eq_add, add_comp, X_comp, C_comp, Fin.val_zero,
      Fin.val_succ]
    simp only [hop, map_mul]
    have hmul (i : Fin K) : C q * X + C q * C (offset K δ i.val) =
        C q * (X + C (offset K δ i.val)) := by rw [mul_add]
    simp_rw [hmul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  change (X + C (offset K δ K)) * (product K δ).comp (C q * X) =
    (C (q ^ (K+1)) * X + C (offset K δ K)) * product K δ
  rw [hcomp, hbase]
  have he : (C q * X + C (offset K δ 0)) * C q ^ K =
      C (q ^ (K + 1)) * X + C (offset K δ K) := by
    rw [add_mul, hlast, pow_succ, map_mul, map_pow]
    ring
  rw [← he]
  ring

private theorem complex_recurrence (K k : ℕ) (δ : ℝ) :
    offset K δ K * (root (2 * δ) ^ (k + 1) - 1) * (product K δ).coeff (k + 1) =
      (root (2 * δ) ^ (K + 1) - root (2 * δ) ^ k) * (product K δ).coeff k := by
  have he := congrArg (fun p : ℂ[X] => p.coeff (k + 1)) (rotate K δ)
  simp only [add_mul, mul_assoc, coeff_add, coeff_X_mul, coeff_C_mul, comp_C_mul_X_coeff] at he
  linear_combination he

/-- Cancellation of the common phase leaves a real sine recurrence.
No condition on the angle is needed for the identity itself. -/
private theorem sine_recurrence (K k : ℕ) (δ : ℝ) :
    (sin (((k : ℝ) + 1) * δ) : ℂ) * (product K δ).coeff (k + 1) =
      (sin (((K : ℝ) + 1 - k) * δ) : ℂ) * (product K δ).coeff k := by
  have hd := gap δ (k + 1) 0
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, sub_zero, pow_zero] at hd
  have hr : offset K δ K * root (((k : ℝ) + 1) * δ) =
      root (((K : ℝ) + 1 + k) * δ) := by
    unfold offset
    rw [← root_add]
    congr 1
    ring
  have he := complex_recurrence K k δ
  rw [hd, gap, Nat.cast_add, Nat.cast_one, ← mul_assoc (offset K δ K),
    ← mul_assoc (offset K δ K), hr] at he
  have hne : root (((K : ℝ) + 1 + k) * δ) * (2 * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  exact mul_left_cancel₀ hne (by simpa only [mul_assoc] using he)

/-- Coefficients of the monic product before dividing by its value at 1.
Both endpoints are 1. The sine used as a divisor is strictly positive
at every interior index, even when the full angle reaches π. -/
private theorem coeff_nonneg (K : ℕ) {δ : ℝ} (hd : 0 < δ)
    (hmax : ((K : ℝ) + 1) * δ ≤ π) (n : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ (product K δ).coeff n = (x : ℂ) := by
  by_cases hn : n ≤ K
  · induction n with
    | zero => exact ⟨1, zero_le_one, by rw [first_coeff, Complex.ofReal_one]⟩
    | succ k ih =>
      obtain ⟨x, hx, he⟩ := ih (by omega)
      have hk : (k : ℝ) + 1 ≤ K := by exact_mod_cast hn
      have hden : 0 < sin (((k : ℝ) + 1) * δ) :=
        sin_pos_of_pos_of_lt_pi (by positivity)
          (lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : (k : ℝ) + 1 < K + 1) hd) hmax)
      have hnum : 0 ≤ sin (((K : ℝ) + 1 - k) * δ) :=
        sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hd.le)
          (le_trans (mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) + 1 - k ≤ K + 1) hd.le)
            hmax)
      refine ⟨sin (((K : ℝ) + 1 - k) * δ) * x / sin (((k : ℝ) + 1) * δ),
        div_nonneg (mul_nonneg hnum hx) hden.le, ?_⟩
      rw [Complex.ofReal_div, Complex.ofReal_mul,
        eq_div_iff (Complex.ofReal_ne_zero.mpr hden.ne'), mul_comm,
        sine_recurrence, he]
  · rcases (show K + 1 ≤ n by omega).eq_or_lt with rfl | hlt
    · exact ⟨1, zero_le_one, by rw [last_coeff, Complex.ofReal_one]⟩
    · refine ⟨0, le_rfl, ?_⟩
      rw [Complex.ofReal_zero]
      exact coeff_eq_zero_of_natDegree_lt (by rw [degree]; exact hlt)

private theorem eval_one_pos (K : ℕ) {δ : ℝ} (hd : 0 < δ)
    (hmax : ((K : ℝ) + 1) * δ ≤ π) :
    ∃ y : ℝ, 0 < y ∧ (product K δ).eval 1 = (y : ℂ) := by
  choose x hx he using coeff_nonneg K hd hmax
  have hzero : x 0 = 1 := by
    apply Complex.ofReal_inj.mp
    rw [← he, first_coeff, Complex.ofReal_one]
  refine ⟨∑ n ∈ Finset.range (K + 2), x n, ?_, ?_⟩
  · exact Finset.sum_pos' (fun n _ => hx n)
      ⟨0, Finset.mem_range.mpr (by omega), by rw [hzero]; exact one_pos⟩
  · have hdeg : (product K δ).natDegree < K + 2 := by rw [degree]; omega
    rw [eval_eq_sum_range' hdeg, Complex.ofReal_sum]
    simp only [he, one_pow, mul_one]

/-- Express the original phases as negatives of the centred progression. -/
private theorem normalized (K : ℕ) {a h : ℝ} (hL : 0 < 2 * a + K * h) :
    SymmetricGrid.polynomial (2 * a + K * h) (fun i : Fin (K + 1) => a + i.val * h) =
      product K (π * h / (2 * a + K * h)) *
        C ((product K (π * h / (2 * a + K * h))).eval 1)⁻¹ := by
  have hr (i : Fin (K + 1)) :
      SymmetricGrid.phase (2 * a + K * h) (a + i.val * h) =
        -offset K (π * h / (2 * a + K * h)) i.val := by
    have he : 2 * π * (a + i.val * h) / (2 * a + K * h) =
        π + (2 * i.val - (K : ℝ)) * (π * h / (2 * a + K * h)) := by
      rw [← mul_div_assoc, add_div' _ _ _ hL.ne', div_left_inj' hL.ne']
      ring
    have hp : root π = -1 := Complex.exp_pi_mul_I
    rw [SymmetricGrid.phase, he, root_add, hp, neg_one_mul, offset]
  simp only [SymmetricGrid.polynomial, hr, product, eval_prod, eval_sub, eval_X, eval_C]

/-- Real arithmetic progressions with step at most twice their first
frequency satisfy the coefficient criterion for opposite pairs. -/
theorem good {K : ℕ} {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (hl : h ≤ 2 * a) :
    SymmetricGrid.Good (2 * a + K * h) (fun i : Fin (K + 1) => a + i.val * h) := by
  have hL : 0 < 2 * a + K * h := by positivity
  let δ := π * h / (2 * a + K * h)
  have hd : 0 < δ := div_pos (mul_pos pi_pos hh) hL
  have hmax : ((K : ℝ) + 1) * δ ≤ π := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ hL]
    linarith [mul_le_mul_of_nonneg_left hl pi_pos.le]
  obtain ⟨y, hy, hsum⟩ := eval_one_pos K hd hmax
  intro n
  obtain ⟨x, hx, he⟩ := coeff_nonneg K hd hmax n
  rw [normalized K hL, coeff_mul_C, he, hsum, ← div_eq_mul_inv, ← Complex.ofReal_div]
  exact ⟨div_nonneg hx hy.le, rfl⟩

end TrigonometricGaps.Progression
