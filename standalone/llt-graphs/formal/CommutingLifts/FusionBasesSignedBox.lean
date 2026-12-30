module
public import CommutingLifts.FusionBasesFibers

/-!
# Independent zero-one steps realize all the signed box vertices
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace Fiber

variable {ι τ : Type*} {s C : ι → ι → ℤ} {B : τ → ι → ℤ}

/-- The cut at a given positive depth is independent of the representative path. -/
theorem Paths.same (h : Paths s) {i j : ι} {a : ℤ} (ha : a ≤ s i j) :
    cut s i a = cut s j a := by
  ext l
  change a ≤ s i l ↔ a ≤ s j l
  have := h.prefix (i := l) ha
  omega

def walk (s : ι → ι → ℤ) (z : Set ι → ℕ → ℤ) (i : ι) : ℕ → ℤ
  | 0 => 0
  | n+1 => walk s z i n + z (cut s i ((n : ℤ)+1)) n

variable {z : Set ι → ℕ → ℤ}

theorem walk_prefix (h : Paths s) (z : Set ι → ℕ → ℤ) (i j : ι)
    (n : ℕ) (hn : (n : ℤ) ≤ s i j) :
    walk s z i n = walk s z j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, walk, ih (by omega), h.same (i := i) (j := j) (a := (n : ℤ)+1) (by omega)]

theorem walk_bound (hz : ∀ A d, z A d = 0 ∨ z A d = 1)
    (s : ι → ι → ℤ) (i : ι) (a b : ℕ) (ab : a ≤ b) :
    0 ≤ walk s z i b - walk s z i a ∧
    walk s z i b - walk s z i a ≤ (b : ℤ) - a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le ab with eq|lt
    · subst a
      omega
    have prev := ih (by omega)
    have := hz (cut s i ((n : ℤ)+1)) n
    rw [walk]
    omega

def point (s : ι → ι → ℤ) (B : τ → ι → ℤ) (z : Set ι → ℕ → ℤ) (t : τ) (i : ι) : ℤ :=
  B t i + walk s z i (s i i).toNat

theorem Box.point_bound (h : Box C s B) (hz : ∀ A d, z A d = 0 ∨ z A d = 1)
    (t : τ) (i j : ι) : point s B z t i - point s B z t j ≤ C i j := by
  have m := h.margin t i j
  have si := h.paths.bound i j
  have sj := h.paths.bound j i
  rw [h.paths.symm j i] at sj
  have nn := h.paths.nonneg i j
  have eq := walk_prefix h.paths z i j (s i j).toNat (by omega)
  have wi := walk_bound hz s i (s i j).toNat (s i i).toNat (by omega)
  have wj := walk_bound hz s j (s i j).toNat (s j j).toNat (by omega)
  unfold point
  omega

theorem point_pinned (s : ι → ι → ℤ) (B : τ → ι → ℤ) (z : Set ι → ℕ → ℤ)
    (t : τ) {i : ι} (hi : s i i = 0) : point s B z t i = B t i := by
  simp [point, hi, walk]

end Fiber

end FusionBases

end
end CommutingLifts
