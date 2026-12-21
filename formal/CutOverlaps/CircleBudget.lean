import CutOverlaps.CircleChain

/-! An exponential degree bound suffices after multiplying
by the fixed number of continuation steps. -/

noncomputable section
open Set
namespace CutOverlaps.Barrier

theorem loss_power (n : ℕ) (pos : 1 ≤ n) : loss n ≤ 298 * n^5 := by
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le pos
  subst n
  unfold loss jump price margin
  ring_nf
  omega

theorem budget (a B : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ N : ℕ, 1 ≤ N →
      1 + a*loss ((B+1)^N) ≤ 2^((b+3)*N) := by
  obtain ⟨b,p,h⟩ := Growth.index (a*298) ((B+1)^5)
  refine ⟨b,p,fun N hn => le_trans ?_ (h N hn)⟩
  have pos : 1 ≤ (B+1)^N := one_le_pow₀ (by omega : 1 ≤ B+1)
  apply Nat.add_le_add_left
  calc
    _ ≤ a*(298*((B+1)^N)^5) := Nat.mul_le_mul_left a (loss_power _ pos)
    _ = (a*298)*((B+1)^5)^N := by rw [←mul_assoc,←pow_mul,←pow_mul,Nat.mul_comm N 5]
    _ ≤ (a*298+1)*((((B+1)^5)+1)^N+(((B+1)^5)+1)^N) :=
      Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.le_add_right _ _))

end CutOverlaps.Barrier
