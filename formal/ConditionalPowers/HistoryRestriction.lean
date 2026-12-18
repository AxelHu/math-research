import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Restriction of finite path masses to predicates on the actual
past. The recurrence is preserved when a surviving child records its
parent history and local acceptance, not merely its current position. -/
noncomputable section
namespace ConditionalPowers.HistoryRestriction
open Finset
variable {I : Type*} [Fintype I]

def restrictHistory (p : ℕ→I→ℝ) (R : ℕ→I→Bool) (k : ℕ) (i : I) : ℝ :=
  if R k i then p k i else 0

theorem restricted_recurrence (p : ℕ→I→ℝ) (K : ℕ→I→I→ℝ)
    (R : ℕ→I→Bool) (A : ℕ→I→I→Bool)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hR : ∀ n i j,K n i j≠0 → R (n+1) j=(R n i && A n i j)) :
    ∀ n j,restrictHistory p R (n+1) j =
      ∑ i,restrictHistory p R n i*(K n i j*(if A n i j then 1 else 0)) := by
  intro n j
  unfold restrictHistory
  rw [hrec]
  have hL :
      (if R (n+1) j then ∑ i,p n i*K n i j else 0) =
        ∑ i,if R (n+1) j then p n i*K n i j else 0 := by
    cases R (n+1) j <;> simp
  rw [hL]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : K n i j=0
  · simp [h]
  · rw [hR n i j h]
    cases R n i <;> cases A n i j <;> simp

omit [Fintype I] in
theorem sum_restrict_retained (p : ℕ→I→ℝ) (R : ℕ→I→Bool) (S : Finset I) (n : ℕ)
    (h : ∀ i∈S,R n i=true) :
    ∑ i∈S,restrictHistory p R n i = ∑ i∈S,p n i := by
  apply Finset.sum_congr rfl
  intro i hi
  simp [restrictHistory,h i hi]

omit [Fintype I] in
theorem restrictHistory_nonneg (p : ℕ→I→ℝ) (R : ℕ→I→Bool)
    (hp : ∀ n i,0≤p n i) (n : ℕ) (i : I) :
    0≤restrictHistory p R n i := by unfold restrictHistory; split <;> simp [hp]

end ConditionalPowers.HistoryRestriction
