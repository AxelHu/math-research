module
public import CommutingLifts.JetTopMatching
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Two-term evaluations of the matching polynomial
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Match
open Equiv
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
lemma two {a b : ι} {σ τ : Perm ι}
    (point : ∀ i, τ i = σ i ∨ τ i = (σ * swap a b) i) :
    τ = σ ∨ τ = σ * swap a b := by
  by_cases h : a = b
  · subst b
    left
    exact Perm.ext (fun i => by simpa using point i)
  have rest : ∀ i, i ≠ a → i ≠ b → τ i = σ i := by
    intro i ha hb
    simpa [Perm.mul_apply, swap_apply_of_ne_of_ne ha hb] using point i
  have hb : τ b = σ b ∨ τ b = σ a := by simpa using point b
  rcases point a with ha | ha
  · left
    apply Perm.ext
    intro i
    by_cases ia : i = a
    · rw [ia, ha]
    by_cases ib : i = b
    · rw [ib]
      exact hb.resolve_right fun e => h (τ.injective (ha.trans e.symm))
    exact rest i ia ib
  · right
    apply Perm.ext
    intro i
    by_cases ia : i = a
    · rw [ia, ha]
    by_cases ib : i = b
    · rw [ib, Perm.mul_apply, swap_apply_right]
      rw [Perm.mul_apply, swap_apply_left] at ha
      exact hb.resolve_left fun e => h (τ.injective (ha.trans e.symm))
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne ia ib, rest i ia ib]

variable {K : Type*} [CommRing K]

def eval (c : Perm ι → K) (M : ι → ι → K) : K :=
  ∑ σ : Perm ι, c σ * ∏ i, M i (σ i)

/-- The two matchings agree off the two marked sources. -/
def trial (K : Type*) [CommRing K] (σ : Perm ι) (a b : ι) (i j : ι) : K :=
  if j = σ i ∨ j = (σ * swap a b) i then 1 else 0

omit [Fintype ι] in
lemma trial_row (σ : Perm ι) (a b : ι) :
    trial K σ a b a = trial K σ a b b := by
  funext j
  simp [trial, or_comm]

lemma eval_trial (c : Perm ι → K) (σ : Perm ι) {a b : ι} (h : a ≠ b) :
    eval c (trial K σ a b) = c σ + c (σ * swap a b) := by
  have ne : σ ≠ σ * swap a b := by
    intro eq
    have e := DFunLike.congr_fun eq a
    exact h (σ.injective (by simpa using e))
  have van : ∀ τ ∈ (univ : Finset (Perm ι)),
      τ ∉ ({σ, σ * swap a b} : Finset (Perm ι)) →
      c τ * ∏ i, trial K σ a b i (τ i) = 0 := by
    intro τ _ nt
    have ex : ∃ i, ¬ (τ i = σ i ∨ τ i = (σ * swap a b) i) := by
      by_contra! e
      apply nt
      simpa using two e
    obtain ⟨i, hi⟩ := ex
    rw [prod_eq_zero (mem_univ i) (show trial K σ a b i (τ i) = 0 from ite_eq_right hi),
        mul_zero]
  unfold eval
  rw [← sum_subset (subset_univ _) van, sum_pair ne]
  simp [trial]

def blank (M : ι → ι → K) (a i j : ι) := if i = a then 0 else M i j
def shear (M : ι → ι → K) (a b i j : ι) :=
  if i = a then M i j + M b j else M i j

lemma eval_blank (c : Perm ι → K) (M : ι → ι → K) (a : ι) :
    eval c (blank M a) = 0 := by
  unfold eval
  apply sum_eq_zero
  intro σ _
  have e : blank M a a (σ a) = 0 := by simp [blank]
  rw [prod_eq_zero (mem_univ a) e, mul_zero]

omit [Fintype ι] in
lemma restore (σ : Perm ι) {a b : ι} (h : a ≠ b) :
    shear (blank (trial K σ a b) a) a b = trial K σ a b := by
  funext i j
  by_cases e : i = a
  · subst i
    simp [shear, blank, Ne.symm h]
    exact congrFun (trial_row σ a b).symm j
  · simp [shear, blank, e]
end Match

end JetTop

end
end CommutingLifts
