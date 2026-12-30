module
public import CommutingLifts.MarkedLayersLattice
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Powering either variable of a cyclic mark and conjugating both
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Power

open Equiv
variable {X Y L K : Type*} [Fintype X] [Fintype Y] [Fintype L] [Field K]

def fixed (v : Perm X) : ℕ := ∑ x, if v x = x then 1 else 0

theorem equivariant {a : Perm X} {b : Perm Y} (s : X ≃ Y)
    (h : ∀ x, s (a x) = b (s x)) : fixed a = fixed b := by
  apply sum_equiv s (by simp)
  intro x _
  rw [← h, s.injective.eq_iff]

theorem fixed_power (v : Perm X) (p : ℕ) (h : Nat.Coprime p (orderOf v)) :
    fixed (v ^ p) = fixed v := by
  apply sum_congr rfl
  intro x _
  have he : (v ^ p) x = x ↔ v x = x := by
    constructor
    · intro hm
      obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime h
      simpa only [ha] using Perm.pow_apply_eq_self_of_apply_eq_self hm a
    exact fun hv => Perm.pow_apply_eq_self_of_apply_eq_self hv p
  simp [he]

/-- Trace sum before dividing by the order of the twist group. -/
def sumMark (D : L → Perm X) (v : Perm X) (w : L → K) : K :=
  ∑ a, w a * (fixed (D a * v) : K)

theorem move {D : L → Perm X} {E : L → Perm Y} {v : Perm X} {z : Perm Y}
    (s : X ≃ Y) (α : Perm L) (twists : ∀ a x, s (D a x) = E (α a) (s x))
    (transport : ∀ x, s (v x) = z (s x)) (w : L → K) :
    sumMark D v (w ∘ α) = sumMark E z w := by
  apply sum_equiv α (by simp)
  intro a _
  have h : fixed (D a * v) = fixed (E (α a) * z) := by
    apply equivariant s
    intro x
    change s (D a (v x)) = E (α a) (z (s x))
    rw [twists, transport]
  simp [h]

variable (D : L → Perm X) (v : Perm X) (α : Perm L) (p : ℕ)
    (comm : ∀ a, Commute (D a) v) (cp : ∀ a, Nat.Coprime p (orderOf (D a * v)))
    (power : ∀ a, D (α a) = D a ^ p)

include comm cp power in
theorem either_variable (w : L → K) :
    sumMark D v (w ∘ α) = sumMark D (v ^ p) w := by
  apply sum_equiv α (by simp)
  intro a _
  simp only [Function.comp_apply, power, ← (comm a).mul_pow, fixed_power _ p (cp a)]

include comm cp power in
theorem period_two (E : L → Perm Y) (z : Perm Y)
    (frobenius : X ≃ Y) (fTwist : ∀ a x, frobenius (D a x) = E (α (α a)) (frobenius x))
    (fMove : ∀ x, frobenius (v x) = z (frobenius x))
    (change : Perm X)
    (cTwist : ∀ a x, change (D (α a) x) = D a (change x))
    (cMove : ∀ x, change (v x) = (v ^ p) (change x)) (w : L → K) :
    sumMark E z w = sumMark D v w := by
  have h (a : L) (x : X) : change (D a x) = D (α.symm a) (change x) := by
    simpa using cTwist (α.symm a) x
  rw [← move frobenius (α * α) fTwist fMove w]
  change sumMark D v ((w ∘ α) ∘ α) = _
  rw [either_variable D v α p comm cp power]
  simpa [Function.comp_def] using (move change α.symm h cMove (w ∘ α)).symm

end Power

end MarkedLayers

end
end CommutingLifts
