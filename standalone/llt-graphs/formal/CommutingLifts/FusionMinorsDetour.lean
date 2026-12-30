module
public import CommutingLifts.FusionMinorsBand

/-!
# Dominating the long diagonals by a path of earlier edges
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionMinors

open Finset
open scoped Classical

namespace Grid

variable {m : ℕ} {C c b : ℕ → ℕ → ℤ}

theorem Highest.correction (h : Highest m C c b)
    {a i : ℕ} (hi : 0 < i) (ha : 2*i ≤ a) (hm : a < m) :
    c (a+1) (i+1) ≤ b (a-1) i + b a (i+1) := by
  have left := h.shorten (a-1) i (by omega) (by omega) hi
  have right := h.shorten a (i+1) (by omega) hm (by omega)
  rw [h.band (i-1) (a-1) (by omega) (by omega),
    Nat.sub_add_cancel (by omega)] at left
  rw [Nat.add_sub_cancel, h.accumulate] at right
  have eb := h.band (i-1) (a+1) (by omega) (by omega)
  have ez := h.accumulate (a+1) (i-1)
  rw [Nat.sub_add_cancel hi, eb] at ez
  have := h.nonneg (a+1) i
  omega

def diagonal (p b : ℕ → ℕ → ℤ) (a i : ℕ) :=
  p a i - p (a+1) (i+1) - b a i - b (a+1) (i+1)

def along (p b : ℕ → ℕ → ℤ) (a i : ℕ) :=
  p (a+1) i - p a i - b a i - b (a+1) i

theorem Highest.detour (h : Highest m C c b)
    {p : ℕ → ℕ → ℤ} (level : ∀ a i, p (a+1) i - p a i = c (a+1) i)
    {a i : ℕ} (hi : 0 < i) (ha : 2*i ≤ a) (hm : a < m) :
    along p b (a-1) i + diagonal p b (a-1) i + along p b a (i+1) ≤
      diagonal p b a i := by
  have bound := h.correction hi ha hm
  rw [← level] at bound
  unfold along diagonal
  rw [Nat.sub_add_cancel (by omega)]
  omega

/-- Transport of a triangle bound. This version only needs a function
T on the indicated diagonal pairs, for instance their new distances. -/
theorem Highest.earlier (h : Highest m C c b)
    {p : ℕ → ℕ → ℤ} (level : ∀ a i, p (a+1) i - p a i = c (a+1) i)
    {i : ℕ} (hi : 0 < i) {T : ℕ → ℤ}
    (initial : T (2*i-1) ≤ diagonal p b (2*i-1) i)
    (via : ∀ a, 2*i ≤ a → a < m →
      T a ≤ along p b (a-1) i + T (a-1) + along p b a (i+1))
    (a : ℕ) (ha : 2*i-1 ≤ a) (hm : a < m) :
    T a ≤ diagonal p b a i := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases hb : 2*i-1 = a+1
    · rw [← hb]
      exact initial
    have prev := ih (by omega) (by omega)
    have h1 := via (a+1) (by omega) hm
    have h2 := h.detour level hi (show 2*i ≤ a+1 by omega) hm
    rw [Nat.add_sub_cancel] at h1 h2
    omega

end Grid

end FusionMinors

end
end CommutingLifts
