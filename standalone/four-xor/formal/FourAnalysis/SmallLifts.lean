module

public import FourAnalysis.Average
public import Mathlib.GroupTheory.FiniteAbelian.Basic

@[expose] public section

/-!
# Torsion height of a finite exponent

The least admissible integer is the maximum of the prime valuations.
An equivalent elementary definition avoids choosing a factorization.
-/

namespace FourAnalysis.Inversion

noncomputable section
open scoped Classical

/-- An upper bound on the maximum prime valuation of the exponent. -/
def Height (m d : ℕ) : Prop := ∀ p i : ℕ, p.Prime → p^i ∣ m → i ≤ d

lemma height_log {m : ℕ} (hm : 0 < m) : Height m (Nat.log 2 m) := by
  intro p i hp hi
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hp.two_le i).trans (Nat.le_of_dvd hm hi))


lemma has_height {m : ℕ} (hm : 0 < m) : ∃ d, Height m d :=
  ⟨_, height_log hm⟩

/-- The maximum prime valuation of m, with value zero also at 0 and 1. -/
def depth (m : ℕ) : ℕ := if hm : 0 < m then Nat.find (has_height hm) else 0

lemma height_depth {m : ℕ} (hm : 0 < m) : Height m (depth m) := by
  rw [depth, dite_eq_left hm]
  exact Nat.find_spec (has_height hm)

lemma depth_min {m d : ℕ} (hm : 0 < m) (h : Height m d) : depth m ≤ d := by
  rw [depth, dite_eq_left hm]
  exact Nat.find_min' (has_height hm) h

lemma depth_le_log {m : ℕ} (hm : 0 < m) : depth m ≤ Nat.log 2 m :=
  depth_min hm (height_log hm)

variable {X : Type*} [AddCommGroup X] [Fintype X]

lemma card_join (H K : AddSubgroup X) :
    Nat.card (H ⊔ K : AddSubgroup X) ≤ Nat.card H * Nat.card K := by
  let f : H × K → (H ⊔ K : AddSubgroup X) := fun z =>
    ⟨z.1.val + z.2.val, AddSubgroup.mem_sup.mpr ⟨_, z.1.property, _, z.2.property, rfl⟩⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_surjective f
  intro z
  obtain ⟨x, hx, y, hy, he⟩ := AddSubgroup.mem_sup.mp z.property
  exact ⟨(⟨x,hx⟩,⟨y,hy⟩), Subtype.ext he⟩


end
end FourAnalysis.Inversion
