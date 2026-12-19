import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite table is represented by the multiplicity of each occupied
output. Subtables can remove arbitrary rows, including entire fibres. -/

noncomputable section

open Finset Real

namespace CoordinateLaws

variable {ι : Type*} [Fintype ι]

def mass (c : ι → ℕ) : ℝ := ∑ i, (c i : ℝ)

def meanLog (c : ι → ℕ) : ℝ :=
  (∑ i, (c i : ℝ) * log (c i)) / mass c

def entropy (c : ι → ℕ) : ℝ := log (mass c) - meanLog c

def moment (q : ℝ) (c : ι → ℕ) : ℝ :=
  ∑ i, exp (q * log (c i))

def pressure (q : ℝ) (c : ι → ℕ) : ℝ :=
  (log (moment q c) - q * log (mass c)) / (1 + q)

def score (q : ℝ) (c d : ι → ℕ) : ℝ :=
  ((1 - q) * entropy d + q * (log (mass d) - log (mass c))) / (1 + q)

theorem mass_pos {c : ι → ℕ} {i : ι} (hi : 0 < c i) : 0 < mass c := by
  have hi' : (0 : ℝ) < c i := by exact_mod_cast hi
  exact lt_of_lt_of_le hi' (single_le_sum (f := fun j => (c j : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_univ i))

theorem moment_pos [Nonempty ι] (q : ℝ) (c : ι → ℕ) : 0 < moment q c :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem mass_eq_cast (c : ι → ℕ) : mass c = ((∑ i, c i : ℕ) : ℝ) := by
  simp [mass]

theorem meanLog_mul {c : ι → ℕ} (hc : 0 < mass c) :
    meanLog c * mass c = ∑ i, (c i : ℝ) * log (c i) :=
  div_mul_cancel₀ _ hc.ne'

theorem score_eq (q : ℝ) (c d : ι → ℕ) :
    score q c d =
    (log (mass d) + (q - 1) * meanLog d - q * log (mass c)) / (1 + q) := by
  unfold score entropy
  congr 1
  ring

theorem tangent (x y : ℝ) : exp x * (1 + y - x) ≤ exp y := by
  calc
    _ = exp x * ((y - x) + 1) := by ring
    _ ≤ exp x * exp (y - x) := mul_le_mul_of_nonneg_left
      (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

theorem exp_count {n : ℕ} (hn : 0 < n) (q : ℝ) :
    exp (q * log (n : ℝ)) = (n : ℝ) * exp ((q - 1) * log (n : ℝ)) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show q * log (n : ℝ) = log (n : ℝ) + (q - 1) * log (n : ℝ) by ring,
    exp_add, exp_log hp]

end CoordinateLaws
