import VariationTests.Moment

/-! A specialization to words in a genuine finite sample. The suffix
is the function on positions with its earlier symbols masked. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

variable {D Ω : Type*} [Fintype D] [Nonempty D] [DecidableEq D] [Fintype Ω]

def suffix (n : ℕ) (pad : D) (d : ℕ → Ω → D) (t : ℕ) (x : Ω) : Fin n → D :=
  fun j => if t ≤ j.val then d j.val x else pad

omit [Fintype D] [Nonempty D] [DecidableEq D] [Fintype Ω] in
theorem suffix_refines (n : ℕ) (pad : D) (d : ℕ → Ω → D) :
    Refines n (suffix n pad d) d := by
  intro i hi x z
  constructor
  · intro hx
    constructor
    · funext j
      by_cases h : i+1 ≤ j.val
      · simpa only [suffix, if_pos h, if_pos (Nat.le_of_succ_le h)] using congrFun hx j
      · simp only [suffix, if_neg h]
    · simpa only [suffix, if_pos (le_refl i)] using congrFun hx ⟨i,hi⟩
  · rintro ⟨hy, hd⟩
    funext j
    rcases lt_trichotomy j.val i with hj | hj | hj
    · simp only [suffix, if_neg (not_le.mpr hj)]
    · simp only [suffix, hj, le_refl, if_true, hd]
    · simpa only [suffix, if_pos (Nat.succ_le_of_lt hj), if_pos hj.le] using congrFun hy j

def uniform (D : Type*) [Fintype D] (_ : D) : ℝ := (Fintype.card D : ℝ)⁻¹

omit [DecidableEq D] in
lemma uniform_pos (a : D) : 0 < uniform D a := by
  unfold uniform
  positivity

omit [DecidableEq D] in
lemma uniform_sum : (∑ a : D, uniform D a) = 1 := by
  have h : (Fintype.card D : ℝ) ≠ 0 := by positivity
  simp only [uniform, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]

/-- Unnormalized entropy deficit of the word distribution. Repeated words
contribute the logarithm of their total mass. -/
def wordKL (n : ℕ) (w : Ω → ℝ) (d : ℕ → Ω → D) : ℝ :=
  let word := fun (x : Ω) (j : Fin n) => d j.val x
  ∑ x, w x * (n * log (Fintype.card D) + log (cell w word (word x)) - log (∑ t, w t))

omit [Nonempty D] in
theorem price_eq_wordKL (n : ℕ) (pad : D) (w : Ω → ℝ) (d : ℕ → Ω → D) :
    price n w (suffix n pad d) d (uniform D) = wordKL n w d := by
  have he : suffix n pad d 0 = (fun x (j : Fin n) => d j.val x) := by
    funext x j
    simp [suffix]
  have ht (x : Ω) : cell w (suffix n pad d n) (suffix n pad d n x) = ∑ t, w t := by
    have hs (z : Ω) : suffix n pad d n z = suffix n pad d n x := by
      funext j
      simp only [suffix, if_neg (not_le.mpr j.isLt)]
    simp [cell, hs]
  unfold price wordKL
  refine sum_congr rfl fun x _ => ?_
  simp only [he, ht, uniform, log_inv, sum_const, card_range, nsmul_eq_mul]
  ring

variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype B] [DecidableEq B]

theorem word_second_moment {n : ℕ} (d : ℕ → Ω → D) (pad : D)
    {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    {v : ℕ → (Fin n → D) → D → E} {g : ℕ → B}
    {K : ℕ → ℕ → ℝ} {L : ℝ} (hn : 0 ≤ L)
    (win : Window n g v K L) (zero : ∀ i < n, ∀ t, ∑ a, v i t a = 0) :
    (∑ x, w x * ‖∑ i ∈ range n, v i (suffix n pad d (i+1) x) (d i x)‖ ^ 2) ≤
      2 * n * L * (∑ x, w x) + 8 * Fintype.card B * L * wordKL n w d := by
  rw [← price_eq_wordKL n pad]
  refine (suffix_refines n pad d).second_moment win hn hw uniform_pos uniform_sum ?_
  intro i hi t
  simp only [blend, uniform, ← Finset.smul_sum, zero i hi t, smul_zero]

end VariationTests
