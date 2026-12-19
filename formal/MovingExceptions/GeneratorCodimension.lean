import MovingExceptions.GeneratorEnds

/-! Turn a degree-e parametrization bound into the two explicit
codimensions of Lemma 11.2. -/
namespace MovingExceptions.Generator
open Finset

theorem loss_ge (b v D : ℕ) : v ≤ loss b v (D+1) := by
  induction v with
  | zero => exact Nat.zero_le _
  | succ v ih =>
    rw [loss_next]
    exact Nat.add_le_add ih (by
      rw [Nat.multichoose_eq,Nat.add_right_comm,Nat.add_sub_cancel]
      exact Nat.choose_pos (by omega))

theorem charge_arithmetic {v k j n z y : ℕ}
    (hv : 1 ≤ v) (hk : 1 ≤ k) (hz : z + v ≤ n) (hy : y + (v-1) ≤ n)
    (hc : j+1 ≤ max (v + k*y) (n-z + k*(z+1))) :
    j + min ((k-1)*(n-z-1)) (k*(n-y)-(v-1)) ≤ k*n := by
  rcases le_max_iff.mp hc with hc|hc
  · apply (Nat.add_le_add_left (min_le_right _ _) j).trans
    have hp : v-1 ≤ k*(n-y) := by
      exact (show v-1 ≤ n-y by omega).trans (Nat.le_mul_of_pos_left _ hk)
    have he : k*(n-y) + k*y = k*n := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    omega
  · apply (Nat.add_le_add_left (min_le_left _ _) j).trans
    have hs : n-z-1 + (z+1) = n := by omega
    have he : (k-1)*(n-z-1) + (n-z-1) + k*(z+1) = k*n := by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk,← Nat.mul_add,hs]
    omega

theorem codimension (b : ℕ) {v k e D j : ℕ} (hv : 1 ≤ v) (hk : 1 ≤ k)
    (he : 1 ≤ e) (hd : e ≤ D) (hc : j + 1 ≤ loss b v e + k * width b D e) :
    j + min ((k-1)*(loss b v D-1)) (k*loss (b+1) (v-1) D-(v-1))
      ≤ k * Nat.multichoose (b+v) D := by
  have hb := hc.trans (generator_ends b v k he hd)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
  have h₁ := loss_ge b v u
  have h₂ := loss_ge (b+1) (v-1) u
  have h₃ := loss_add b v u
  have h₄ := loss_add (b+1) (v-1) u
  unfold loss at *
  rw [show b+1+(v-1) = b+v by omega] at h₂ h₄ ⊢
  apply charge_arithmetic hv hk _ _ hb
  all_goals
    simp only [Nat.succ_eq_add_one] at *
    omega

end MovingExceptions.Generator
