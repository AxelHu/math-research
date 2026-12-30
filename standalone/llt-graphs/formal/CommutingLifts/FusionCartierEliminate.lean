module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Solving integral linear systems away from a finite set of characteristics
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {ι τ : Type*} [DecidableEq ι]

/-- Only columns in s are used; the ambient vector makes substitution easy. -/
def rhs (K : Type) [Field K] (s : Finset ι) (A : τ → ι → ℤ) (b : τ → ℤ) : Prop :=
  ∃ f : ι → K, ∀ r, ∑ i ∈ s, (A r i : K) * f i = (b r : K)

def pivotRow (A : τ → ι → ℤ) (r : τ) (j : ι) (b : τ → ℤ) (t : τ) : ℤ :=
  A r j * b t - A t j * b r

def reduced (A : τ → ι → ℤ) (r : τ) (j : ι) (t : τ) (i : ι) : ℤ :=
  A r j * A t i - A t j * A r i

omit [DecidableEq ι] in
theorem reduced_sum {K : Type} [Field K] (s : Finset ι)
    (A : τ → ι → ℤ) (r : τ) (j : ι) (t : τ) (f : ι → K) :
    ∑ i ∈ s, (reduced A r j t i : K) * f i =
      (A r j : K) * ∑ i ∈ s, (A t i : K) * f i -
      (A t j : K) * ∑ i ∈ s, (A r i : K) * f i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [reduced, sub_mul, mul_assoc]

theorem rhs_reduction {K : Type} [Field K] {s : Finset ι}
    {A : τ → ι → ℤ} {r : τ} {j : ι} {b : τ → ℤ}
    (hj : j ∉ s) (hr : (A r j : K) ≠ 0) :
    rhs K (insert j s) A b ↔ rhs K s (reduced A r j) (pivotRow A r j b) := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f, ?_⟩
    intro t
    have ht := h t
    have hu := h r
    rw [sum_insert hj] at ht hu
    rw [reduced_sum]
    simp only [pivotRow, Int.cast_sub, Int.cast_mul]
    rw [← ht, ← hu]
    ring
  · rintro ⟨f,h⟩
    let x := ((b r : K) - ∑ i ∈ s, (A r i : K) * f i) / A r j
    refine ⟨fun i => if i = j then x else f i, ?_⟩
    intro t
    have he : ∑ i ∈ s, (A t i : K) * (if i = j then x else f i) =
        ∑ i ∈ s, (A t i : K) * f i := by
      apply sum_congr rfl
      intro i hi
      have hn : i ≠ j := fun h' => hj (h' ▸ hi)
      simp [hn]
    rw [sum_insert hj, he]
    simp only [↓reduceIte]
    have ht := h t
    rw [reduced_sum] at ht
    simp only [pivotRow, Int.cast_sub, Int.cast_mul] at ht
    apply mul_left_cancel₀ hr
    have hx : (A r j : K) * x = (b r : K) - ∑ i ∈ s, (A r i : K) * f i :=
      mul_div_cancel₀ _ hr
    rw [mul_add, mul_left_comm (A r j : K), hx]
    linear_combination ht

/-- An explicit good reduction principle, with no finiteness required of
the row type. Only finitely many pivot rows are inspected. -/
theorem uniform_rhs (s : Finset ι) (A : τ → ι → ℤ) (b : τ → ℤ) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ C : Prop, ∀ (K : Type) [Field K],
      (n : K) ≠ 0 → (rhs K s A b ↔ C) := by
  induction s using Finset.induction_on generalizing A b with
  | empty =>
    by_cases h : ∀ t, b t = 0
    · refine ⟨1, one_ne_zero, True, ?_⟩
      intro K _ _
      exact iff_true_intro ⟨0, fun t => by simp [h t]⟩
    push Not at h
    obtain ⟨t, ht⟩ := h
    refine ⟨b t, ht, False, ?_⟩
    intro K _ hn
    apply iff_false_intro
    rintro ⟨f,hf⟩
    exact hn (by simpa using (hf t).symm)
  | @insert j s hj ih =>
    by_cases h : ∀ t, A t j = 0
    · obtain ⟨n, hn, C, hc⟩ := ih A b
      refine ⟨n, hn, C, ?_⟩
      intro K _ he
      rw [← hc K he]
      simp [rhs, sum_insert hj, h]
    push Not at h
    obtain ⟨r, hr⟩ := h
    obtain ⟨n, hn, C, hc⟩ := ih (reduced A r j) (pivotRow A r j b)
    refine ⟨n * A r j, mul_ne_zero hn hr, C, ?_⟩
    intro K _ he
    rw [Int.cast_mul, mul_ne_zero_iff] at he
    rw [rhs_reduction hj he.2, hc K he.1]

end FusionCartier

end
end CommutingLifts
