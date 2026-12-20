import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation by the two integer moments of the codes of the tree nodes. -/
namespace DelayedFibres

open Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
variable (level : I → J) (p n : I → ℤ)

def countAt (level : I → J) (p : I → ℤ) (j : J) :=
  ∑ i ∈ univ.filter (fun i => level i = j), p i

lemma level_sum (w : J → ℤ) :
    ∑ j, countAt level p j * w j = ∑ i, p i * w (level i) := by
  rw [← sum_fiberwise univ level (fun i => p i * w (level i))]
  apply sum_congr rfl
  intro j _
  rw [countAt, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem level_counts (hn : ∀ i, 0 ≤ n i) (hp : ∀ j, countAt level p j ≤ 1)
    (parity : ∀ j, ∃ b : ℤ, countAt level n j = countAt level p j + 2 * b)
    (rank : ∑ i, p i = ∑ i, n i) :
    ∀ j, countAt level n j = countAt level p j := by
  have hle (j : J) : 0 ≤ countAt level n j - countAt level p j := by
    obtain ⟨b, hb⟩ := parity j
    have h : 0 ≤ countAt level n j := sum_nonneg fun i _ => hn i
    have := hp j
    omega
  have hzero : ∑ j, (countAt level n j - countAt level p j) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    simp only [countAt, sum_fiberwise]
    exact rank.symm
  intro j
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => hle i)).mp hzero j (mem_univ _))

variable (g : I → ℤ) (x : ℤ)

omit [Fintype J] [DecidableEq J] in
lemma square_moment (rank : ∑ i, p i = ∑ i, n i)
    (first : ∑ i, p i * g i = ∑ i, n i * g i)
    (second : ∑ i, p i * g i ^ 2 = ∑ i, n i * g i ^ 2) :
    ∑ i, p i * (g i - x) ^ 2 = ∑ i, n i * (g i - x) ^ 2 := by
  have expand (f : I → ℤ) : ∑ i, f i * (g i - x) ^ 2 =
      (∑ i, f i * g i ^ 2) - (∑ i, f i * g i) * (2*x) + (∑ i, f i) * x^2 := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [expand, expand, rank, first, second]

/-- The positive entries are at the nearest codes to the path endpoint.
All nonzero entries on the negative side are strictly farther at their level.
Under equality of the colors both sides vanish. -/
theorem no_conflict (w : J → ℤ) (hn : ∀ i, 0 ≤ n i) (hp : ∀ i, 0 ≤ p i)
    (thin : ∀ j, countAt level p j ≤ 1)
    (parity : ∀ j, ∃ b : ℤ, countAt level n j = countAt level p j + 2 * b)
    (rank : ∑ i, p i = ∑ i, n i)
    (first : ∑ i, p i * g i = ∑ i, n i * g i)
    (second : ∑ i, p i * g i ^ 2 = ∑ i, n i * g i ^ 2)
    (nearest : ∀ i, 0 < p i → (g i - x) ^ 2 = w (level i))
    (farther : ∀ i, 0 < n i → w (level i) < (g i - x) ^ 2) :
    ∀ i, p i = 0 ∧ n i = 0 := by
  have hc := level_counts level p n hn thin parity rank
  have he : ∑ i, n i * ((g i - x) ^ 2 - w (level i)) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, sub_eq_zero, ← square_moment p n g x rank first second,
      ← level_sum level n w]
    simp_rw [hc]
    rw [level_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases (hp i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul, zero_mul]
    · rw [nearest i hi]
  have hnonneg (i : I) : 0 ≤ n i * ((g i - x) ^ 2 - w (level i)) := by
    rcases (hn i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · exact (mul_pos hi (sub_pos.mpr (farther i hi))).le
  have hz (i : I) : n i = 0 := by
    rcases (hn i).eq_or_lt with hi | hi
    · exact hi.symm
    have hh := (sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp he i (mem_univ _)
    exact False.elim ((mul_pos hi (sub_pos.mpr (farther i hi))).ne hh.symm)
  simp_rw [hz, sum_const_zero] at rank
  exact fun i => ⟨(sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp rank i (mem_univ _), hz i⟩

end DelayedFibres
