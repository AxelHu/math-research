import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The integer conversion: sums of reversed radix words, translation
of suffixes, and the final separation of the remaining indices. -/

namespace SidonPeaks

/-- Encoding of n digits starting at i, with no-carry radices 2r. -/
def encode (r x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => x i + 2 * r i * encode r x n (i+1)

variable {G : Type*} [CommMonoid G]

/-- The group element represented by this string of digits. -/
def word (g : ℕ → G) (x : ℕ → ℕ) : ℕ → ℕ → G
  | 0, _ => 1
  | n+1, i => g i ^ x i * word g x n (i+1)

/-- This implication is all that is needed; group products need not
determine the integer sum. -/
theorem recover (r x y z w : ℕ → ℕ)
    (hx : ∀ i, x i < r i) (hy : ∀ i, y i < r i)
    (hz : ∀ i, z i < r i) (hw : ∀ i, w i < r i)
    (g : ℕ → G) (n i : ℕ)
    (h : encode r x n i + encode r y n i = encode r z n i + encode r w n i) :
    word g x n i * word g y n i = word g z n i * word g w n i := by
  induction n generalizing i with
  | zero => simp [word]
  | succ n ih =>
    simp only [encode] at h
    have he : x i + y i + 2*r i*(encode r x n (i+1) + encode r y n (i+1)) =
        z i + w i + 2*r i*(encode r z n (i+1) + encode r w n (i+1)) := by
      simpa only [mul_add, add_add_add_comm (x i), add_add_add_comm (z i)] using h
    have hc := congrArg (fun a => a % (2*r i)) he
    have hi := hx i
    have hj := hy i
    have hk := hz i
    have hl := hw i
    dsimp only at hc
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show x i + y i < 2*r i by omega),
      Nat.mod_eq_of_lt (show z i + w i < 2*r i by omega)] at hc
    rw [hc] at he
    have tail := Nat.mul_left_cancel (by omega : 0 < 2 * r i) (Nat.add_left_cancel he)
    simp only [word]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (g i ^ z i), ← pow_add, ← pow_add,
      hc, ih (i+1) tail]

/-- A minimum of 2B·F(t)−m·t gives a suffix with the claimed lower
bound for every prefix after translation. No wraparound is used. -/
theorem suffix (B : ℕ) (m : ℤ) (hm : 0 ≤ m)
    (F : ℕ → ℤ) (start : F 0 = 0) (last : F B = m) :
    ∃ t : ℕ, t ≤ B ∧ ∀ y : ℕ, y ≤ B →
      m*y ≤ 2*(B : ℤ)*(F (min (t+y) B) - F t) := by
  obtain ⟨t,ht,h⟩ := Finset.exists_min_image (Finset.range (B+1))
    (fun i => 2*(B : ℤ)*F i - m*i) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨t, Nat.le_of_lt_succ (Finset.mem_range.mp ht), ?_⟩
  intro y hy
  by_cases e : t+y ≤ B
  · have h' := h (t+y) (Finset.mem_range.mpr (by omega))
    rw [min_eq_left e]
    push_cast at h'
    linarith
  · have h' := h 0 (Finset.mem_range.mpr (by omega))
    rw [min_eq_right (by omega : B ≤ t+y), last]
    rw [start, Nat.cast_zero] at h'
    have ty : (t : ℤ) + (y : ℤ) ≤ 2*(B : ℤ) := by
      have := Finset.mem_range.mp ht
      omega
    linarith [mul_le_mul_of_nonneg_left ty hm]

/-- If two points are in one short residue arc, their difference
cannot equal a middle residue minus a small positive integer. -/
theorem window (M a a' b b' : ℤ) (hM : 0 < M)
    (near : ∃ n : ℤ, 16 * |a-a'-n*M| ≤ M)
    (middle : ∃ l : ℤ, 3*M ≤ 8*(b-l*M) ∧ 8*(b-l*M) ≤ 5*M)
    (small : 0 ≤ b' ∧ 8*b' ≤ M) : a-a' ≠ b-b' := by
  obtain ⟨n,hn⟩ := near
  obtain ⟨l,hl,hl'⟩ := middle
  intro h
  rw [h] at hn
  have lo := neg_le_abs (b-b'-n*M)
  have hi := le_abs_self (b-b'-n*M)
  rcases le_or_gt n l with he | he
  · linarith [mul_le_mul_of_nonneg_right he hM.le]
  · have h' : l + 1 ≤ n := by omega
    linarith [mul_le_mul_of_nonneg_right h' hM.le]

/-- If each larger layer is well spaced and only the last three
positions need a residue window, distinct residual layers cannot tie. -/
theorem residual_indices (a a' b b' : ℤ) (j k l : ℕ) (hl : l ≤ k)
    (hk : k ≤ j) (e : a-a' = b-b')
    (sep : l < k → b' < b)
    (spacing : k+3 ≤ j → a ≠ a' → b-b' < |a-a'|)
    (recent : k ≤ j → j < k+3 → l < k → ∃ M : ℤ, 0 < M ∧
      (∃ n : ℤ, 16 * |a-a'-n*M| ≤ M) ∧
      (∃ i : ℤ, 3*M ≤ 8*(b-i*M) ∧ 8*(b-i*M) ≤ 5*M) ∧
      0 ≤ b' ∧ 8*b' ≤ M) : l = k := by
  by_contra hn
  have he : l < k := lt_of_le_of_ne hl hn
  rcases le_or_gt (k+3) j with far | near
  · have hb := sep he
    have neq : a ≠ a' := by omega
    have hs := spacing far neq
    rw [e, abs_of_pos (sub_pos.mpr hb)] at hs
    exact lt_irrefl _ hs
  · obtain ⟨M,hM,v,p,s⟩ := recent hk near he
    exact window M a a' b b' hM v p s e

end SidonPeaks
