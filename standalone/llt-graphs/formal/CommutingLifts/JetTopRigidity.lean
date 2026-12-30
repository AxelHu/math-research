module
public import CommutingLifts.JetTopExchange
public import CommutingLifts.JetTopSparse

/-!
# Polynomial row invariance forces a single determinant
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Match
open Equiv
variable {ι K : Type*} [Fintype ι] [CommRing K]
variable {x y : ι → ℕ} {c : Perm ι → K}

/-- The zero pattern on the selected rectangular array. -/
def Valid (x y : ι → ℕ) (M : ι → ι → K) : Prop :=
  ∀ i j, M i j ≠ 0 → x i < y j

/-- The elementary shears from the simple-degree tests on active rows. -/
def Fixed (x y : ι → ℕ) (c : Perm ι → K) : Prop :=
  ∀ M, Valid x y M → ∀ a b, a ≠ b → x a ≤ x b →
      eval c (shear M a b) = eval c M

lemma exchange_sign (fix : Fixed x y c) {σ : Perm ι} (hf : Fits x y σ)
    {a b : ι} (ne : a ≠ b) (le : x a ≤ x b) (he : Fits x y (σ * swap a b)) :
    c (σ * swap a b) = -c σ := by
  have hv : Valid x y (blank (trial K σ a b) a) := by
    intro i j hn
    by_cases good : j = σ i ∨ j = (σ * swap a b) i
    · rcases good with rfl | rfl
      · exact hf i
      · exact he i
    · exact False.elim (hn (by simp only [blank, trial, ite_eq_right good, ite_self]))
  have eq := fix _ hv _ _ ne le
  rw [restore _ ne, eval_blank, eval_trial _ _ ne] at eq
  exact eq_neg_of_add_eq_zero_right eq

def parity (K : Type*) [CommRing K] (σ : Perm ι) : K :=
  ((Perm.sign σ : ℤ) : K)

lemma parity_square (σ : Perm ι) : parity K σ * parity K σ = 1 := by
  unfold parity
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

lemma aligned (fix : Fixed x y c) {σ τ : Perm ι} (hf : Fits x y σ)
    (ht : Fits x y τ) : c σ * parity K σ = c τ * parity K τ := by
  apply propagate (fun u => c u * parity K u) _ hf ht
  intro u hu a b ne le hafter
  rw [exchange_sign fix hu ne le hafter]
  simp [parity, Perm.sign_mul, Perm.sign_swap ne]

theorem determinant (fix : Fixed x y c) {σ : Perm ι} (hf : Fits x y σ)
    (M : ι → ι → K) (hv : Valid x y M) :
    eval c M = (c σ * parity K σ) * (Matrix.of (fun j i => M i j)).det := by
  rw [Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Matrix.of_apply]
  by_cases ht : Fits x y τ
  · rw [aligned fix hf ht, ← mul_assoc,
        show ((Perm.sign τ : ℤ) : K) = parity K τ from rfl,
        mul_assoc (c τ) (parity K τ), parity_square, mul_one]
  · unfold Fits at ht
    push Not at ht
    obtain ⟨i, hi⟩ := ht
    have hzero : M i (τ i) = 0 := by
      by_contra e
      exact not_lt_of_ge hi (hv _ _ e)
    rw [prod_eq_zero (mem_univ i) hzero]
    simp

lemma no_prefix {x y : ι → ℕ} (h : ¬ Prefix x y)
    (c : Perm ι → K) (M : ι → ι → K) (hv : Valid x y M) : eval c M = 0 := by
  unfold eval
  apply sum_eq_zero
  intro σ _
  have e : ¬ Fits x y σ := fun fit => h ((prefix_iff x y).mpr ⟨σ, fit⟩)
  unfold Fits at e
  push Not at e
  obtain ⟨i, hi⟩ := e
  have van : M i (σ i) = 0 := by
    by_contra ne
    exact not_lt_of_ge hi (hv _ _ ne)
  rw [prod_eq_zero (mem_univ i) van, mul_zero]

theorem rigidity (fix : Fixed x y c) :
    ∃ z, ∀ M : ι → ι → K, Valid x y M →
      eval c M = z * (Matrix.of (fun j i => M i j)).det := by
  by_cases h : Prefix x y
  · obtain ⟨σ, fit⟩ := (prefix_iff x y).mp h
    exact ⟨_, fun M valid => determinant fix fit M valid⟩
  · refine ⟨0, ?_⟩
    intro M hv
    rw [no_prefix h c M hv, zero_mul]
end Match

end JetTop

end
end CommutingLifts
