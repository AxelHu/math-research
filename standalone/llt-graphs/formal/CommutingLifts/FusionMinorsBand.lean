module
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Order.Basic

/-!
# The sharp support bound on the highest arrays
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Grid

/-- C a i is the prefix count in letter a through column i.
The indices at zero are kept in the statements to simplify subtraction. -/
structure Highest (m : ℕ) (C c b : ℕ → ℕ → ℤ) : Prop where
  zero : ∀ a, C a 0 = 0
  accumulate : ∀ a i, C a (i+1) = C a i + c a (i+1)
  nonneg : ∀ a i, 0 ≤ c a i
  shorten : ∀ a i, 0 < a → a < m → 0 < i →
    b a i = max 0 (C (a+1) i - C a (i-1))
  vertex : ∀ a i, 0 ≤ b a i
  vertical : ∀ a i, 0 < a → a < m → 0 < i →
    b a i + b (a+1) i ≤ c (a+1) i

variable {m : ℕ} {C c b : ℕ → ℕ → ℤ}

theorem Highest.saturates (h : Highest m C c b) (i : ℕ)
    (prev : ∀ a, 2*i < a → a ≤ m → C a i = 0)
    (hsize : 2*i+2 ≤ m) :
    b (2*i+1) (i+1) = c (2*i+2) (i+1) ∧ b (2*i+2) (i+1) = 0 := by
  have v := h.vertical (2*i+1) (i+1) (by omega) (by omega) (by omega)
  have a := h.shorten (2*i+1) (i+1) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel, prev _ (by omega) (by omega), h.accumulate,
    prev _ (by omega) (by omega)] at a
  rw [show 2*i+1+1 = 2*i+2 from rfl] at a v
  have := h.vertex (2*i+2) (i+1)
  omega

theorem Highest.band (h : Highest m C c b) (i : ℕ) :
    ∀ a, 2*i < a → a ≤ m → C a i = 0 := by
  induction i with
  | zero => exact fun a _ _ => h.zero a
  | succ i prev =>
    have tail (t : ℕ) (ht : 2*i+2+t ≤ m) : b (2*i+2+t) (i+1) = 0 := by
      induction t with
      | zero => exact (h.saturates i prev ht).2
      | succ t ih =>
        have lower := ih (by omega)
        have upper := h.shorten (2*i+2+t) (i+1) (by omega) (by omega) (by omega)
        rw [Nat.add_sub_cancel, prev _ (by omega) (by omega), h.accumulate,
          prev _ (by omega) (by omega)] at upper
        have edge := h.vertical (2*i+2+t) (i+1) (by omega) (by omega) (by omega)
        have pos := h.vertex (2*i+2+t+1) (i+1)
        rw [← Nat.add_assoc]
        omega
    intro a ha ham
    obtain ⟨t, ht⟩ : ∃ t, a = 2*i+2+t+1 := ⟨a-(2*i+3), by omega⟩
    subst a
    have lower := tail t (by omega)
    have upper := h.shorten (2*i+2+t) (i+1) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel, prev _ (by omega) (by omega)] at upper
    have pos := h.nonneg (2*i+2+t+1) (i+1)
    rw [h.accumulate, prev _ (by omega) (by omega)]
    rw [h.accumulate, prev _ (by omega) (by omega)] at upper
    omega

theorem Highest.outside (h : Highest m C c b) {a i : ℕ}
    (hi : 0 < i) (ha : 2*i < a) (hm : a ≤ m) : c a i = 0 := by
  cases i with
  | zero => omega
  | succ i =>
    have eq := h.band (i+1) a ha hm
    rw [h.accumulate, h.band i a (by omega) hm] at eq
    omega

end Grid

end FusionMinors

end
end CommutingLifts
