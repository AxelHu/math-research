module
public import CommutingLifts.WittLayersThreshold

/-!
# Separating multiplicity from the unknown residue field degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Sample

/-- Degree 2a+2. -/
def even (a r d : ℕ) : ℕ :=
  if r = 0 ∨ a < d then 0 else
    ∑ i ∈ range (a - d + 1), (r - 1).choose (2 * i + 1)

variable {P Q x a : ℕ} {l : List ℕ}

namespace Top

variable (t : Top Q P x)
include t

omit t in
theorem before (hl : ∀ y ∈ l, eligible Q P y ∧ y ≤ x)
    (ha : a < P/x) : tally P l (odd a) = 0 := by
  apply vanish hl
  intro s d hd
  by_cases hs : s = 0
  · simp [odd, hs]
  have hs' := Nat.mul_le_mul_right (P/x) (Nat.pos_of_ne_zero hs)
  change 1 * (P/x) ≤ s * (P/x) at hs'
  rw [one_mul] at hs'
  have hlt := ha.trans_le (hs'.trans hd)
  simp [odd, hlt]

theorem first (hl : ∀ y ∈ l, eligible Q P y ∧ y ≤ x) :
    tally P l (odd (P/x)) = l.count x := by
  rw [← Nat.choose_one_right (l.count x)]
  apply t.minimum hl
  intro s d hd
  rcases s with _ | (_ | s)
  · simp [odd]
  · change 1 * (P/x) ≤ d at hd
    rw [one_mul] at hd
    rcases hd.eq_or_lt with h | h
    · simp [odd, h]
    · simp [odd, h, h.ne']
  have hs := Nat.mul_le_mul_right (P/x) (show 2 ≤ s + 1 + 1 by omega)
  rw [two_mul] at hs
  have h := t.positive
  have hd' : P/x < d := by omega
  simp [odd, hd']

theorem pair (hl : ∀ y ∈ l, eligible Q P y ∧ y ≤ x) :
    tally P l (even (2 * (P/x))) = (l.count x).choose 2 := by
  apply t.minimum hl
  intro s d hd
  rcases s with _ | (_ | (_ | s))
  · simp [even]
  · simp [even]
  · rcases hd.eq_or_lt with h | h
    · simp [even, ← h]
    · simp [even, h, h.ne']
  have hs := Nat.mul_le_mul_right (P/x) (show 2 + 1 ≤ s + 1 + 1 + 1 by omega)
  rw [add_mul, one_mul] at hs
  have h := t.positive
  have hd' : 2 * (P/x) < d := by omega
  simp [even, hd']

end Top

/-- f is the extension degree of the coefficient field. -/
def decode (first second : ℕ) := first / (1 + second * 2 / first)

theorem degree_of_ratio {f m : ℕ} (hf : 0 < f) (hm : 0 < m) :
    decode (f * m) (f * m.choose 2) = f := by
  have hbin : m.choose 2 * 2 = m * (m - 1) := by
    simpa using Nat.choose_succ_right_eq m 1
  unfold decode
  rw [mul_assoc f (m.choose 2), hbin, ← mul_assoc, Nat.mul_div_cancel_left _ (Nat.mul_pos hf hm)]
  rw [show 1 + (m - 1) = m by omega, Nat.mul_div_cancel _ hm]

theorem field_degree (t : Top Q P x) (hl : ∀ y ∈ l, eligible Q P y ∧ y ≤ x)
    (hx : x ∈ l) {f : ℕ} (hf : 0 < f) :
    decode (f * tally P l (odd (P/x))) (f * tally P l (even (2*(P/x)))) = f := by
  rw [t.first hl, t.pair hl]
  exact degree_of_ratio hf (List.count_pos_iff.mpr hx)

end Sample

end WittLayers

end
end CommutingLifts
