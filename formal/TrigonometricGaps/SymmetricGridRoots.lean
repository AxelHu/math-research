import TrigonometricGaps.MellinRoots
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots

/-!
# The polynomial of the contact masses

In the scaled variable a frequency t is represented by exp(2πit/L).
The m prescribed roots and the value at 1 determine the polynomial
of the m+1 masses, including when some interior masses are zero.
-/

noncomputable section

open Real Polynomial

namespace TrigonometricGaps.SymmetricGrid

variable {m : ℕ} {a : Fin m → ℝ} {L : ℝ}

/-- Phase increment from one node to the next. -/
def phase (L t : ℝ) : ℂ := Mellin.root (2 * π * t / L)

/-- The monic product divided by its value at 1. -/
def polynomial (L : ℝ) (a : Fin m → ℝ) : ℂ[X] :=
  (∏ i, (X - C (phase L (a i)))) * C ((∏ i, (1 - phase L (a i)))⁻¹)

/-- Every coefficient is real and nonnegative. Zero masses are allowed. -/
def Good (L : ℝ) (a : Fin m → ℝ) : Prop :=
  ∀ n : ℕ, 0 ≤ ((polynomial L a).coeff n).re ∧ ((polynomial L a).coeff n).im = 0

/-- Coefficients in order, from the left endpoint to the right. -/
def weights (L : ℝ) (a : Fin m → ℝ) (l : Fin (m + 1)) : ℝ :=
  ((polynomial L a).coeff l.val).re

/-- The polynomial with the proposed real masses as coefficients. -/
def massPoly (w : Fin (m + 1) → ℝ) : ℂ[X] :=
  ofFn (m + 1) (fun i => (w i : ℂ))

theorem period_pos [NeZero m] (hp : ∀ i, 0 < a i) (hs : ∀ i, a i + a i.rev = L) :
    0 < L :=
  (hs 0) ▸ add_pos (hp 0) (hp (Fin.rev 0))

theorem below_period (hp : ∀ i, 0 < a i) (hs : ∀ i, a i + a i.rev = L) :
    ∀ i, a i < L := by
  intro i
  linarith [hp i.rev, hs i]

theorem phase_eq_iff (hL : 0 < L) (s t : ℝ) :
    phase L s = phase L t ↔ ∃ k : ℤ, s = t + k * L := by
  unfold phase Mellin.root
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hi : 2 * π * s / L = 2 * π * t / L + (k : ℝ) * (2 * π) := by
      simpa [Complex.mul_im] using congrArg Complex.im hk
    field_simp at hi
    linarith
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hi : 2 * π * (t + (k : ℝ) * L) / L = 2 * π * t / L + (k : ℝ) * (2 * π) := by
      field_simp
    rw [hi]
    push_cast
    ring

private theorem angle_mem (hL : 0 < L) (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L)
    (i : Fin m) : 2 * π * a i / L ∈ Set.Ico 0 (2 * π) :=
  ⟨(div_pos (mul_pos (by positivity) (hp i)) hL).le,
    (div_lt_iff₀ hL).mpr (mul_lt_mul_of_pos_left (hu i) (by positivity))⟩

theorem phase_ne_one (hL : 0 < L) (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L)
    (i : Fin m) : phase L (a i) ≠ 1 := by
  intro h
  have he : Mellin.root (2 * π * a i / L) = Mellin.root 0 := by
    simpa [phase, Mellin.root] using h
  have hpos : 0 < 2 * π * a i / L := div_pos (mul_pos (by positivity) (hp i)) hL
  exact hpos.ne' (Mellin.root_inj (angle_mem hL hp hu i) ⟨le_rfl, by positivity⟩ he)

private theorem denominator_ne_zero (hL : 0 < L) (hp : ∀ i, 0 < a i)
    (hu : ∀ i, a i < L) : (∏ i, (1 - phase L (a i))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (phase_ne_one hL hp hu i).symm

theorem polynomial_degree (hL : 0 < L) (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L) :
    (polynomial L a).natDegree = m := by
  rw [polynomial, natDegree_mul_C (inv_ne_zero (denominator_ne_zero hL hp hu)),
    natDegree_finset_prod_X_sub_C_eq_card, Finset.card_fin]

theorem polynomial_eval (L : ℝ) (a : Fin m → ℝ) (z : ℂ) :
    (polynomial L a).eval z = (∏ i, (z - phase L (a i))) / ∏ i, (1 - phase L (a i)) := by
  simp only [polynomial, eval_mul, eval_prod, eval_sub, eval_X, eval_C, div_eq_mul_inv]

theorem polynomial_one (hL : 0 < L) (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L) :
    (polynomial L a).eval 1 = 1 := by
  rw [polynomial_eval, div_self (denominator_ne_zero hL hp hu)]

theorem polynomial_zero_iff (hL : 0 < L) (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L)
    (t : ℝ) : (polynomial L a).eval (phase L t) = 0 ↔
      ∃ i, ∃ k : ℤ, t = a i + k * L := by
  rw [polynomial_eval, div_eq_zero_iff, or_iff_left (denominator_ne_zero hL hp hu)]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, phase_eq_iff hL]

theorem polynomial_root (hL : 0 < L) (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L)
    (i : Fin m) : (polynomial L a).eval (phase L (a i)) = 0 :=
  (polynomial_zero_iff hL hp hu _).mpr ⟨i, 0, by simp⟩

theorem constant_ne_zero (hL : 0 < L) (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L) :
    (polynomial L a).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, polynomial_eval]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (denominator_ne_zero hL hp hu)
  exact fun i _ => sub_ne_zero.mpr (Ne.symm (Complex.exp_ne_zero _))

theorem massPoly_coeff (w : Fin (m + 1) → ℝ) (l : Fin (m + 1)) :
    (massPoly w).coeff l.val = (w l : ℂ) :=
  ofFn_coeff_eq_val_of_lt _ l.isLt

theorem massPoly_eval (w : Fin (m + 1) → ℝ) (z : ℂ) :
    (massPoly w).eval z = ∑ l, (w l : ℂ) * z ^ l.val := by
  have hd : (massPoly w).natDegree < m + 1 :=
    ofFn_natDegree_lt (Nat.succ_pos _) _
  rw [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range]
  simp only [massPoly_coeff]

theorem massPoly_one (w : Fin (m + 1) → ℝ) :
    (massPoly w).eval 1 = ((∑ l, w l : ℝ) : ℂ) := by
  simp [massPoly_eval]

/-- Interpolate at the m distinct phases and 1, with the latter
corresponding to total mass. -/
theorem massPoly_eq (hL : 0 < L) (ha : StrictMono a) (hp : ∀ i, 0 < a i)
    (hu : ∀ i, a i < L) {w : Fin (m + 1) → ℝ} (hsum : ∑ l, w l = 1)
    (hz : ∀ i, (massPoly w).eval (phase L (a i)) = 0) :
    massPoly w = polynomial L a := by
  let nodes := Option.elim' (1 : ℂ) (fun i => phase L (a i))
  have hinj : Function.Injective nodes := by
    rintro (_ | i) (_ | j) he
    · rfl
    · exact False.elim (phase_ne_one hL hp hu j he.symm)
    · exact False.elim (phase_ne_one hL hp hu i he)
    · have hangle := Mellin.root_inj (angle_mem hL hp hu i) (angle_mem hL hp hu j) he
      have heq := (div_left_inj' hL.ne').mp hangle
      exact congrArg some (ha.injective (mul_left_cancel₀ (by positivity : 2 * π ≠ 0) heq))
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ hinj ?_ ?_
  · rintro (_ | i)
    · change (massPoly w).eval 1 = (polynomial L a).eval 1
      rw [massPoly_one, hsum, Complex.ofReal_one, polynomial_one hL hp hu]
    · exact (hz i).trans (polynomial_root hL hp hu i).symm
  · rw [Fintype.card_option, Fintype.card_fin, polynomial_degree hL hp hu, max_lt_iff]
    exact ⟨ofFn_natDegree_lt (Nat.succ_pos _) _, Nat.lt_succ_self _⟩

theorem good_of_massPoly {w : Fin (m + 1) → ℝ} (hw : ∀ l, 0 ≤ w l)
    (he : massPoly w = polynomial L a) : Good L a := by
  intro n
  rw [← he]
  by_cases hn : n < m + 1
  · rw [massPoly, ofFn_coeff_eq_val_of_lt _ hn, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hw _, rfl⟩
  · rw [massPoly, ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hn)]
    exact ⟨le_rfl, rfl⟩

theorem eq_weights_of_massPoly {w : Fin (m + 1) → ℝ}
    (he : massPoly w = polynomial L a) : w = weights L a := by
  funext l
  rw [weights, ← he, massPoly_coeff, Complex.ofReal_re]

theorem Good.weights_nonneg (hg : Good L a) (l : Fin (m + 1)) : 0 ≤ weights L a l :=
  (hg l.val).1

theorem Good.massPoly_weights (hg : Good L a) (hL : 0 < L) (hp : ∀ i, 0 < a i)
    (hu : ∀ i, a i < L) : massPoly (weights L a) = polynomial L a := by
  have hd : (polynomial L a).natDegree < m + 1 := by
    rw [polynomial_degree hL hp hu]
    exact Nat.lt_succ_self _
  refine Eq.trans ?_ (ofFn_comp_toFn_eq_id_of_natDegree_lt hd)
  unfold massPoly
  apply congrArg (ofFn (m + 1))
  funext l
  change ((weights L a l : ℝ) : ℂ) = (polynomial L a).coeff l.val
  exact Complex.ext rfl (hg l.val).2.symm

theorem Good.sum_weights (hg : Good L a) (hL : 0 < L) (hp : ∀ i, 0 < a i)
    (hu : ∀ i, a i < L) : ∑ l, weights L a l = 1 := by
  apply Complex.ofReal_inj.mp
  rw [← massPoly_one, hg.massPoly_weights hL hp hu, polynomial_one hL hp hu, Complex.ofReal_one]

/-- A probability on the nodes cannot lose either endpoint. -/
theorem endpoints_pos (hL : 0 < L) (hp : ∀ i, 0 < a i) (hu : ∀ i, a i < L)
    {w : Fin (m + 1) → ℝ} (hw : ∀ l, 0 ≤ w l) (he : massPoly w = polynomial L a) :
    0 < w 0 ∧ 0 < w (Fin.last m) := by
  have hpos (l : Fin (m + 1)) (h : (polynomial L a).coeff l.val ≠ 0) : 0 < w l := by
    apply (hw l).lt_of_ne
    intro heq
    apply h
    rw [← he, massPoly_coeff, ← heq, Complex.ofReal_zero]
  refine ⟨hpos 0 (constant_ne_zero hL hp hu), hpos _ ?_⟩
  have hne : polynomial L a ≠ 0 := by
    intro hz
    have he1 := polynomial_one hL hp hu
    rw [hz, eval_zero] at he1
    exact zero_ne_one he1
  have hlead : (polynomial L a).coeff (polynomial L a).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr hne
  rw [polynomial_degree hL hp hu] at hlead
  exact hlead

end TrigonometricGaps.SymmetricGrid
