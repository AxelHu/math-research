import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Polynomial fields inside a real Lie algebra

The bracket uses the actual complex derivative. A high power yields all
real polynomial fields. The coefficient of a complex monomial can also
be recovered as a constant field by repeated bracketing with one.
-/

noncomputable section
namespace AnalyticOverlaps.Field

abbrev Space := Submodule ℝ (ℂ → ℂ)

def power (n : ℕ) : ℂ → ℂ := fun z => z ^ n

def bracket (f g : ℂ → ℂ) (z : ℂ) : ℂ := f z * deriv g z - g z * deriv f z

/-- Closure under real linear combinations is part of the type of G. -/
structure LieClosed (G : Space) : Prop where
  one : power 0 ∈ G
  bracket_mem : ∀ {f g : ℂ → ℂ}, f ∈ G → g ∈ G → bracket f g ∈ G

def AllPolynomials (G : Space) : Prop :=
  ∀ p : Polynomial ℝ, (fun z => p.eval₂ (algebraMap ℝ ℂ) z) ∈ G

lemma power_hasDerivAt (n : ℕ) (z : ℂ) :
    HasDerivAt (power n) ((n : ℂ) * z ^ (n - 1)) z := by
  simpa [power] using (hasDerivAt_id' z).pow n

lemma bracket_one_monomial (n : ℕ) (a : ℂ) :
    bracket (power 0) (fun z => z ^ (n + 1) * a) =
    ((n : ℝ) + 1) • (fun z : ℂ => z ^ n * a) := by
  funext z
  have hd : deriv (fun z : ℂ => z ^ (n + 1) * a) z =
      ((↑(n + 1) : ℂ) * z ^ (n + 1 - 1)) * a :=
    ((power_hasDerivAt (n + 1) z).mul_const a).deriv
  rw [bracket, hd, (power_hasDerivAt 0 z).deriv]
  simp [power, Complex.real_smul, mul_assoc]

lemma bracket_two_power (n : ℕ) :
    bracket (power 2) (power (n + 3)) =
    ((n : ℝ) + 1) • power (n + 4) := by
  funext z
  rw [bracket, (power_hasDerivAt (n + 3) z).deriv, (power_hasDerivAt 2 z).deriv]
  simp [power, Complex.real_smul, pow_succ]
  ring

variable {G : Space}

lemma LieClosed.lower (L : LieClosed G) {n : ℕ} {a : ℂ}
    (h : (fun z : ℂ => z ^ (n + 1) * a) ∈ G) :
    (fun z : ℂ => z ^ n * a) ∈ G := by
  have hb := L.bracket_mem L.one h
  rw [bracket_one_monomial] at hb
  exact (G.smul_mem_iff (show (n : ℝ) + 1 ≠ 0 by positivity)).mp hb

lemma LieClosed.coefficient_mem (L : LieClosed G) {n : ℕ} {a : ℂ}
    (h : (fun z : ℂ => z ^ n * a) ∈ G) : (fun _ : ℂ => a) ∈ G := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (L.lower h)

lemma LieClosed.lower_power (L : LieClosed G) {n : ℕ}
    (h : power (n + 1) ∈ G) : power n ∈ G := by
  have h' : (fun z : ℂ => z ^ (n + 1) * (1 : ℂ)) ∈ G := by
    simpa [power] using h
  simpa [power] using L.lower h'

lemma LieClosed.power_le (L : LieClosed G) {m n : ℕ}
    (h : power n ∈ G) (hle : m ≤ n) : power m ∈ G := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih (L.lower_power h)

lemma LieClosed.powers_of_high (L : LieClosed G) {m : ℕ}
    (hm : 3 ≤ m) (h : power m ∈ G) (n : ℕ) : power n ∈ G := by
  have h3 := L.power_le h hm
  by_cases hn : n ≤ 3
  · exact L.power_le h3 hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  clear hn
  rw [Nat.add_comm]
  induction k with
  | zero => simpa using h3
  | succ k ih =>
    have hb := L.bracket_mem (L.power_le h3 (show 2 ≤ 3 by decide)) ih
    rw [bracket_two_power] at hb
    exact (G.smul_mem_iff (show (k : ℝ) + 1 ≠ 0 by positivity)).mp hb

lemma allPolynomials_of_powers (h : ∀ n, power n ∈ G) :
    AllPolynomials G := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    exact G.add_mem hp hq
  | monomial n a =>
    have hm := G.smul_mem a (h n)
    convert hm using 1
    funext z
    rw [Polynomial.eval₂_monomial, Pi.smul_apply]
    exact Complex.real_smul.symm

/-- One coefficient of order at least three will suffice for the full
polynomial conclusion once its monomial has been isolated. -/
theorem LieClosed.allPolynomials_of_high (L : LieClosed G) {n : ℕ}
    (hn : 3 ≤ n) (h : power n ∈ G) : AllPolynomials G :=
  allPolynomials_of_powers (L.powers_of_high hn h)

end AnalyticOverlaps.Field
