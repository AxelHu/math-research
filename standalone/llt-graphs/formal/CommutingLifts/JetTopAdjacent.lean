module
public import CommutingLifts.JetTopChange
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Separation of adjacent transfers in a triangular interpolation formula
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Tensor
variable {I S K : Type*} [Fintype I] [Fintype S] [CommRing K]

/-- Weight of all nonzero polarized coefficients. -/
def Fixed (F : (I → S) → K) (μ : (S → ℕ) → ℕ) : Prop :=
  ∀ w, F w ≠ 0 → ∀ d, total d w = μ d

/-- A unipotent substitution, triangular in the displayed mode number. -/
def Tri (d : S → ℕ) (P : S → S → K) : Prop :=
  (∀ a, P a a = 1) ∧ ∀ a b, P a b ≠ 0 → a = b ∨ d b < d a

def mixed (P : S → S → K) (F : (I → S) → K) (v : I → S) : K :=
  ∑ w, F w * ∏ i, P (w i) (v i)

/-- The coefficient of the elementary column derivative after polarization. -/
def step (a b : S) (F : (I → S) → K) (v : I → S) : K :=
  ∑ w, if Single w v a b then F w else 0

variable {d : S → ℕ} {P : S → S → K}
  {F : (I → S) → K} {μ : (S → ℕ) → ℕ}

omit [Fintype S] in
lemma triangular (hp : Tri d P) {w v : I → S} (hne : (∏ i, P (w i) (v i)) ≠ 0) :
    ∀ i, w i = v i ∨ d (v i) < d (w i) := by
  intro i
  apply hp.2
  intro zero
  exact hne (prod_eq_zero (mem_univ i) zero)

omit [Fintype S] in
lemma strictly_lower (hp : Tri d P) {w v : I → S}
    (hne : (∏ i, P (w i) (v i)) ≠ 0) (ne : w ≠ v) :
    total d v < total d w := by
  have e := triangular hp hne
  unfold total
  apply sum_lt_sum
  · intro i _
    rcases e i with h | h
    · rw [h]
    · exact h.le
  · have diff : ∃ i, w i ≠ v i := by
      by_contra! h
      exact ne (funext h)
    obtain ⟨i, hi⟩ := diff
    exact ⟨i, mem_univ _, (e i).resolve_left hi⟩

theorem top_coefficient (hp : Tri d P) (hf : Fixed F μ)
    (v : I → S) (hv : μ d ≤ total d v) : mixed P F v = F v := by
  unfold mixed
  rw [sum_eq_single v]
  · simp [hp.1]
  · intro w _ ne
    by_cases fw : F w = 0
    · rw [fw, zero_mul]
    by_cases h : (∏ i, P (w i) (v i)) = 0
    · rw [h, mul_zero]
    have lt := strictly_lower hp h ne
    exact False.elim (not_lt_of_ge (le_trans (hf w fw d).le hv) lt)
  · simp

omit [Fintype S] in
theorem single_factor (hp : Tri d P) {w v : I → S} {a b : S}
    (h : Single w v a b) :
    (∏ i, P (w i) (v i)) = P a b := by
  obtain ⟨i, rfl, rfl, e⟩ := h
  rw [prod_eq_single i]
  · intro j _ ne
    rw [e j ne, hp.1]
  · simp

theorem next_coefficient (hp : Tri d P) (hf : Fixed F μ) {a b : S}
    (adj : d a = d b + 1) (v : I → S)
    (hv : ∀ c, μ c + c b = total c v + c a) :
    mixed P F v = step a b F v * P a b := by
  unfold mixed step
  rw [sum_mul]
  apply sum_congr rfl
  intro w _
  by_cases one : Single w v a b
  · rw [ite_eq_left one, single_factor hp one]
  rw [ite_eq_right one, zero_mul]
  by_cases fw : F w = 0
  · rw [fw, zero_mul]
  by_cases h : (∏ i, P (w i) (v i)) = 0
  · rw [h, mul_zero]
  have deg : total d w = total d v + 1 := by
    rw [hf w fw d]
    have := hv d
    omega
  obtain ⟨i, hi, eq⟩ := one_drop d (triangular hp h) deg
  have iden := identify hi (c := a) (d := b) (fun c => by
    have e := total_erase c eq
    rw [hf w fw c] at e
    have := hv c
    omega)
  exact False.elim (one ⟨i, iden.1, iden.2, eq⟩)

theorem adjacent_vanish [IsDomain K] (hp : Tri d P) (hf : Fixed F μ)
    (extreme : ∀ v, total d v < μ d → mixed P F v = 0)
    {a b : S} (adj : d a = d b + 1) (ne : P a b ≠ 0) :
    step a b F = 0 := by
  funext v
  change step a b F v = 0
  by_cases hv : ∀ c, μ c + c b = total c v + c a
  · have lt : total d v < μ d := by have := hv d; omega
    apply (mul_eq_zero.mp _).resolve_right ne
    rw [← next_coefficient hp hf adj _ hv, extreme _ lt]
  · unfold step
    apply sum_eq_zero
    intro w _
    split
    next h =>
      by_contra fw
      apply hv
      intro c
      rw [← hf w fw c]
      exact h.totals c
    · rfl
end Tensor

end JetTop

end
end CommutingLifts
