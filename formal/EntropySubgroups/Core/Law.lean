import EntropySubgroups.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Label masses and independent sums

We use a probability function on the whole finite group, allowing zero
masses away from the image of the labels. Identities for information
densities are evaluated on the positive support only.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss

namespace EntropySubgroups.Core

variable {Ω G : Type*} [Fintype Ω] [DecidableEq G]
    (w : Ω → ℝ) (Y : Ω → G)

/-- Push the labels to their common value space, combining repetitions. -/
def law (x : G) : ℝ := ∑ i, if Y i = x then w i else 0

theorem law_nonneg (hw : ∀ i, 0 < w i) (x : G) : 0 ≤ law w Y x := by
  apply sum_nonneg
  intro i _
  split <;> simp [(hw i).le]

theorem law_pos (hw : ∀ i, 0 < w i) (i : Ω) : 0 < law w Y (Y i) := by
  have h := single_le_sum (s := univ) (f := fun j => if Y j = Y i then w j else 0)
    (fun j _ => by dsimp only; split <;> simp [(hw j).le]) (mem_univ i)
  exact lt_of_lt_of_le (hw i) (by simpa only [law, if_true] using h)

theorem label_of_law_pos {x : G} (h : 0 < law w Y x) : ∃ i, Y i = x := by
  by_contra! hn
  simp only [law, if_neg (hn _), sum_const_zero, lt_self_iff_false] at h

theorem law_at_label (i : Ω) : law w Y (Y i) = discreteAtom w Y i := by
  classical
  refine sum_congr rfl fun j _ => ?_
  by_cases hji : Y j = Y i
  · simp only [if_pos hji]
  · simp only [if_neg hji]

section Finite
variable [Fintype G]

theorem law_sum (f : G → ℝ) :
    ∑ x, law w Y x * f x = ∑ i, w i * f (Y i) := by
  simp only [law, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]

theorem law_total (hs : ∑ i, w i = 1) : ∑ x, law w Y x = 1 := by
  simpa only [mul_one, hs] using law_sum w Y (fun _ => 1)

theorem law_event (A : Finset G) :
    ∑ x ∈ A, law w Y x = ∑ i, if Y i ∈ A then w i else 0 := by
  simpa only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter] using
    law_sum w Y (fun x => if x ∈ A then 1 else 0)

theorem law_entropy :
    ∑ x, law w Y x * (-log (law w Y x)) = discreteEntropy w Y := by
  classical
  rw [law_sum w Y (fun x => -log (law w Y x))]
  simp only [law_at_label, discreteEntropy]

end Finite

variable [AddCommGroup G]

/-- The law of the sum of two independent copies. -/
def pairLaw : G → ℝ :=
  law (fun a : Ω × Ω => w a.1 * w a.2) (fun a => Y a.1 + Y a.2)

theorem pairLaw_nonneg (hw : ∀ i, 0 < w i) (x : G) : 0 ≤ pairLaw w Y x :=
  law_nonneg (fun a : Ω × Ω => w a.1 * w a.2) (fun a => Y a.1 + Y a.2)
    (fun a => mul_pos (hw a.1) (hw a.2)) x

theorem pairLaw_pos (hw : ∀ i, 0 < w i) {x y : G}
    (hx : 0 < law w Y x) (hy : 0 < law w Y y) : 0 < pairLaw w Y (x+y) := by
  obtain ⟨i, rfl⟩ := label_of_law_pos w Y hx
  obtain ⟨j, rfl⟩ := label_of_law_pos w Y hy
  exact law_pos (fun a : Ω × Ω => w a.1 * w a.2) (fun a => Y a.1 + Y a.2)
    (fun a => mul_pos (hw a.1) (hw a.2)) (i,j)

variable [Fintype G]

theorem pairLaw_total (hs : ∑ i, w i = 1) : ∑ x, pairLaw w Y x = 1 := by
  apply law_total
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hs, mul_one]

theorem sum_pair_function (f : G → ℝ) :
    ∑ x, law w Y x * (∑ y, law w Y y * f (x+y)) =
      ∑ a : Ω × Ω, w a.1 * w a.2 * f (Y a.1 + Y a.2) := by
  rw [law_sum w Y (fun x => ∑ y, law w Y y * f (x+y)), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [law_sum w Y (fun y => f (Y i + y)), mul_sum]
  simp only [mul_assoc]

end EntropySubgroups.Core
