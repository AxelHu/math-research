module
public import CommutingLifts.OrbitalWebBoard

/-!
# Triangular block columns and the matrix-polynomial criterion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrbitalWeb

open Finset
open scoped Classical

namespace Factor
open MulOpposite

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
variable (X : Module.End Rᵐᵒᵖ M) (J : ℕ → M) (as : List R)

/-- The block columns, from top to bottom, numbered from one. -/
def bidiag := ∀ (i : ℕ) (hi : i < as.length),
    X (J (i+1)) = J i + op as[i] • J (i+1)

theorem arrive (hx : bidiag X J as) : chain X (J as.length) as = J 0 := by
  induction as generalizing J with
  | nil => rfl
  | cons a as ih =>
    have ht : bidiag X (fun i => J (i+1)) as := by
      intro i hi
      exact hx (i+1) (by simpa)
    have h := ih _ ht
    have e := hx 0 (by simp)
    simp only [List.getElem_cons_zero] at e
    rw [chain, List.length_cons, h, e, add_sub_cancel_right]

variable (π : ℕ → M →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ)
def coords (n : ℕ) :=
    ∀ i < n, ∀ j < n, π (j+1) (J (i+1)) = if j = i then 1 else 0

theorem triangular (hx : bidiag X J as) (hp : coords J π as.length)
    (t i j : ℕ) (ht : t+i < as.length) (hj : j ≤ i) :
    π (j+1) ((X^t) (J (t+i+1))) = if j = i then 1 else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, zero_add]
    exact hp i (by omega) j (by omega)
  | succ t ih =>
    have h₁ := ih i (by omega) hj
    have h₂ := ih (i+1) (by omega) (by omega)
    rw [show t + (i+1) + 1 = (t+1+i)+1 by omega, ite_eq_right (by omega)] at h₂
    rw [pow_succ, mul_apply_eq_comp, hx _ ht, map_add, map_smul,
      map_add, map_smul, h₂, smul_zero, add_zero, show t+1+i = t+i+1 by omega, h₁]

theorem independent (hx : bidiag X J as) (hp : coords J π as.length)
    (g : ℕ → R) (m : ℕ) (hm : m ≤ as.length)
    (h : ∑ i ∈ range m, op (g i) • (X^i) (J as.length) = 0) :
    ∀ i < m, g i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ] at h
    let k := as.length - (m+1)
    have hpiv (t : ℕ) (ht : t ≤ m) :
        π (k+1) ((X^t) (J as.length)) = if t = m then 1 else 0 := by
      have h' := triangular X J as π hx hp t (as.length - (t+1)) k
        (by omega) (by unfold k; omega)
      rw [show t+(as.length-(t+1))+1 = as.length by omega] at h'
      simp only [h', show k = as.length-(t+1) ↔ t = m by unfold k; omega]
    have h' := congrArg (π (k+1)) h
    rw [map_add, map_sum, map_smul, hpiv m le_rfl, ite_eq_left rfl, smul_eq_mul,
      mul_one, map_zero, sum_eq_zero, zero_add] at h'
    · have hg : g m = 0 := op_injective (by simpa using h')
      rw [hg, op_zero, zero_smul, add_zero] at h
      intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he|hl
      · rwa [he]
      · exact ih (by omega) h i hl
    · intro i hi
      have hi' := mem_range.mp hi
      rw [map_smul, hpiv i (by omega), ite_eq_right (by omega), smul_zero]

theorem all_blocks (hx : bidiag X J as) (hz : J 0 = 0)
    (hp : coords J π as.length) :
    (∀ j ≤ as.length, (X^as.length) (J j) = 0) ↔
       ∀ i < as.length, coeff as i = 0 := by
  rw [← criterion X (J as.length) as ((arrive _ _ _ hx).trans hz)
    (fun g => independent X J as π hx hp g as.length le_rfl)]
  constructor
  · exact fun h => h _ le_rfl
  · intro h j hj
    induction hj using Nat.decreasingInduction with
    | self => exact h
    | of_succ j hj ih =>
      have e : J j = X (J (j+1)) - op as[j] • J (j+1) := by
        rw [hx j hj, add_sub_cancel_right]
      rw [e, map_sub, map_smul, ih, smul_zero, sub_zero,
        ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, ih, map_zero]

end Factor

end OrbitalWeb

end
end CommutingLifts
