import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact coding for the reversal obstruction

The alphabet is the family in Section 7.3. An outermost letter is the
head of a list. We prove decoding for the actual maps on ℂ, first on
the preserving subalphabet and then with a prescribed reversal pattern
and prescribed coarse labels. Neither proof assumes 4k² + 1 is prime.
-/

noncomputable section

open scoped ComplexConjugate

namespace TranscendentalSlopes

local notation "G" => GaussianInt

def p (k : ℕ) : ℕ := 4*k^2 + 1

def alpha (k : ℕ) : G := ⟨2 * (k : ℤ), 1⟩

def q (k : ℕ) : G := 2 * star (alpha k)

/-- The first two coordinates record the Gaussian residue modulo two. -/
abbrev Digit (k : ℕ) := Fin 2 × Fin 2 × Fin (p k)

variable {k : ℕ}

def digit (d : Digit k) : G :=
  ⟨(d.1.val : ℤ) + 2 * (d.2.2.val : ℤ), d.2.1.val⟩

/-- The extra symbol none is the conjugating similarity. -/
abbrev Letter (k : ℕ) := Option (Digit k)

def label : Letter k → Option (Fin (p k)) := Option.map fun d => d.2.2

/-- The actual composition with the first letter on the outside. -/
def applyWord : List (Letter k) → ℂ → ℂ
  | [], z => z
  | none :: w, z => conj (applyWord w z) / 2
  | some d :: w, z => ((alpha k : ℂ) * applyWord w z + (digit d : ℂ)) / (q k : ℂ)

theorem alpha_norm (k : ℕ) : alpha k * star (alpha k) = (p k : G) := by
  apply Zsqrtd.ext <;> simp [alpha, p, pow_two]
  all_goals ring

private theorem q_ne (k : ℕ) : q k ≠ 0 := by
  intro h
  have hh := congrArg Zsqrtd.im h
  simp [q, alpha] at hh

private theorem two_ne : (2 : G) ≠ 0 := by decide

theorem alpha_two (k : ℕ) : IsCoprime (2 : G) (alpha k) := by
  refine ⟨⟨0, k⟩, ⟨0, -1⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [alpha]
  ring

theorem p_two (k : ℕ) : IsCoprime (2 : G) (p k : G) := by
  refine ⟨⟨-2 * (k : ℤ)^2, 0⟩, 1, ?_⟩
  apply Zsqrtd.ext <;> simp [p, pow_two]
  all_goals ring

/-- Explicit coprimality also for composite norms. -/
theorem q_alpha (k : ℕ) : IsCoprime (q k) (alpha k) := by
  refine (alpha_two k).mul_left ?_
  refine ⟨⟨-(k : ℤ), 0⟩, ⟨k, -1⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [alpha]
  ring

private theorem bit_eq {a b : Digit k} (h : (2 : G) ∣ digit a - digit b) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  obtain ⟨u, hu⟩ := h
  have hr := congrArg Zsqrtd.re hu
  have hi := congrArg Zsqrtd.im hu
  simp [digit] at hr hi
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- The four small digits are recoverable modulo two once c is specified. -/
theorem digit_mod_two {a b : Digit k} (hc : a.2.2 = b.2.2)
    (h : (2 : G) ∣ digit a - digit b) : a = b := by
  obtain ⟨hr, hi⟩ := bit_eq h
  exact Prod.ext hr (Prod.ext hi hc)

private theorem small_multiple {a b : Fin (p k)} {z : ℤ}
    (h : (a.val : ℤ) - b.val = (p k : ℤ) * z) : a = b := by
  have h0 : (0 : ℤ) ≤ p k := by positivity
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have ht := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) h0
    rw [mul_neg_one] at ht
    omega
  · rw [hz, mul_zero] at h
    omega
  · have ht := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) h0
    rw [mul_one] at ht
    omega

/-- Injectivity of all 4p digit labels modulo q. -/
theorem digit_mod_q {a b : Digit k} (h : q k ∣ digit a - digit b) : a = b := by
  obtain ⟨hr, hi⟩ := bit_eq ((dvd_mul_right 2 (star (alpha k))).trans h)
  have hdiff : digit a - digit b = 2 * ((a.2.2.val : G) - b.2.2.val) := by
    apply Zsqrtd.ext <;> simp [digit, hr, hi]
    ring
  rw [q, hdiff, mul_dvd_mul_iff_left two_ne] at h
  obtain ⟨u, hu⟩ := h
  have hre := congrArg Zsqrtd.re hu
  have him := congrArg Zsqrtd.im hu
  simp [alpha] at hre him
  refine Prod.ext hr (Prod.ext hi (small_multiple (z := u.im) ?_))
  rw [hre]
  simp only [p, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  linear_combination 2 * (k : ℤ) * him

/-! Two elementary steps in the induction. Removing the outer letter drops
one power of the modulus. With the inner word known, cancellation gives the
outer digit modulo the original modulus. -/

private theorem inner {B R X Y U V : G} {n : ℕ} (hco : IsCoprime B R)
    (h : B^(n+1) ∣ (R * X + B^n * U) - (R * Y + B^n * V)) :
    B^n ∣ X - Y := by
  have hh := (pow_dvd_pow B (Nat.le_succ n)).trans h
  rw [show (R * X + B^n * U) - (R * Y + B^n * V) =
      R * (X-Y) + B^n * (U-V) by ring] at hh
  exact hco.pow_left.dvd_of_dvd_mul_left
    ((dvd_add_left (dvd_mul_right (B^n) (U-V))).mp hh)

private theorem outer {B R X U V : G} {n : ℕ} (hB : B ≠ 0)
    (h : B^(n+1) ∣ (R * X + B^n * U) - (R * X + B^n * V)) :
    B ∣ U - V := by
  rw [pow_succ, add_sub_add_left_eq_sub, ← mul_sub] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hB)).mp h

/-- Translation after clearing the q-denominator on a preserving word. -/
def pureNum : List (Digit k) → G
  | [] => 0
  | d :: w => alpha k * pureNum w + (q k)^w.length * digit d

theorem pure_residue {w v : List (Digit k)} (hlen : w.length = v.length)
    (h : q k ^ w.length ∣ pureNum w - pureNum v) : w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons a w ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hl : w.length = v.length := Nat.succ.inj hlen
      rw [List.length_cons, pureNum, pureNum, ← hl] at h
      have hw := ih hl (inner (q_alpha k) h)
      subst v
      have hab := digit_mod_q (outer (q_ne k) h)
      rw [hab]

theorem clear_pure (w : List (Digit k)) :
    (pureNum w : ℂ) = (q k : ℂ)^w.length * applyWord (w.map some) 0 := by
  induction w with
  | nil => simp [pureNum, applyWord]
  | cons a w ih =>
    have hq : (q k : ℂ) ≠ 0 := by simpa using q_ne k
    simp only [pureNum, map_add, map_mul, map_pow, List.length_cons, List.map_cons,
      applyWord, ih, pow_succ]
    field_simp

/-- Pure preserving words of the same length are determined by their
translations, hence by their composed similarities. -/
theorem pure_recovery {w v : List (Digit k)} (hlen : w.length = v.length)
    (heq : applyWord (w.map some) 0 = applyWord (v.map some) 0) : w = v := by
  have hnum : pureNum w = pureNum v := by
    apply GaussianInt.toComplex_injective
    rw [clear_pure, clear_pure, hlen, heq]
  apply pure_residue hlen
  rw [hnum, sub_self]
  exact dvd_zero _

/-! A common denominator for words of arbitrary orientation. The extra factor
p at every step is a unit modulo 2. The numerator is used for decoding only. -/

def mixedNum : List (Letter k) → G
  | [] => 0
  | none :: w => (p k : G) * star (mixedNum w)
  | some d :: w => (alpha k)^2 * mixedNum w +
      2^w.length * ((p k : G)^w.length * alpha k * digit d)

private theorem from_conjugate {x : G} {n : ℕ} (h : (2 : G)^n ∣ star x) :
    (2 : G)^n ∣ x := by
  obtain ⟨u, hu⟩ := h
  have hh := congrArg star hu
  rw [star_star, star_mul, star_pow, star_ofNat, mul_comm] at hh
  exact ⟨star u, hh⟩

private theorem strip_reversal {x y : G} {n : ℕ}
    (h : (2 : G)^(n+1) ∣ (p k : G) * star x - (p k : G) * star y) :
    (2 : G)^n ∣ x - y := by
  rw [← mul_sub, ← star_sub] at h
  apply from_conjugate
  exact (p_two k).pow_left.dvd_of_dvd_mul_left ((pow_dvd_pow _ (Nat.le_succ n)).trans h)

/-- A full word is determined by the reversal positions, the coarse digit
labels and the Gaussian numerator modulo 2 to the length of the word. -/
theorem mixed_residue {w v : List (Letter k)} (hl : w.map label = v.map label)
    (h : (2 : G)^w.length ∣ mixedNum w - mixedNum v) : w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons a w ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at hl
      obtain ⟨hab, htail⟩ := hl
      have hn : w.length = v.length := by simpa using congrArg List.length htail
      cases a <;> cases b
      · rw [List.length_cons, mixedNum, mixedNum] at h
        rw [ih htail (strip_reversal h)]
      · simp [label] at hab
      · simp [label] at hab
      · rw [List.length_cons, mixedNum, mixedNum, ← hn] at h
        have hw := ih htail (inner (alpha_two k).pow_right h)
        subst v
        have hd := outer two_ne h
        rw [← mul_sub] at hd
        have hc : IsCoprime (2 : G) ((p k : G)^w.length * alpha k) :=
          (p_two k).pow_right.mul_right (alpha_two k)
        have he := digit_mod_two (by simpa [label] using hab) (hc.dvd_of_dvd_mul_left hd)
        rw [he]

private theorem q_alpha_complex (k : ℕ) :
    (q k : ℂ) * (alpha k : ℂ) = 2 * (p k : ℂ) := by
  have h : q k * alpha k = 2 * (p k : G) := by
    rw [q, mul_assoc, mul_comm (star (alpha k)), alpha_norm]
  simpa only [map_mul, map_ofNat, map_natCast] using congrArg GaussianInt.toComplex h

theorem clear_mixed (w : List (Letter k)) :
    (mixedNum w : ℂ) = (2 * (p k : ℂ))^w.length * applyWord w 0 := by
  induction w with
  | nil => simp [mixedNum, applyWord]
  | cons a w ih =>
    cases a with
    | none =>
      simp only [mixedNum, map_mul, map_natCast, GaussianInt.toComplex_star, ih, map_pow,
        map_ofNat, List.length_cons, applyWord, pow_succ]
      ring
    | some d =>
      have hq : (q k : ℂ) ≠ 0 := by simpa using q_ne k
      simp only [mixedNum, map_add, map_mul, map_pow, map_ofNat, map_natCast,
        List.length_cons, applyWord, ih]
      rw [pow_succ (2 * (p k : ℂ)) w.length]
      simp only [mul_pow]
      rw [← q_alpha_complex]
      field_simp

/-- Conditional injectivity on the full alphabet, at every word length.
Only the image of the origin is needed. -/
theorem mixed_recovery {w v : List (Letter k)} (hl : w.map label = v.map label)
    (heq : applyWord w 0 = applyWord v 0) : w = v := by
  have hn : w.length = v.length := by simpa using congrArg List.length hl
  have hnum : mixedNum w = mixedNum v := by
    apply GaussianInt.toComplex_injective
    rw [clear_mixed, clear_mixed, hn, heq]
  apply mixed_residue hl
  rw [hnum, sub_self]
  exact dvd_zero _

end TranscendentalSlopes
