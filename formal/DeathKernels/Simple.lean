import DeathKernels.Triangular

/-! A lower triangular matrix with distinct diagonal entries has an
abelian commutant among lower triangular matrices. No infinite sums
are used in this step. -/

noncomputable section
namespace DeathKernels

open Finset

variable {P K L : Kernel}

theorem zero_of_diagonal (hP : Lower P) (hi : Function.Injective (diag P))
    (hK : Lower K) (hc : Commutes P K) (hd : ∀ n, K n n = 0) : K = 0 := by
  suffices ∀ n j, K n j = 0 by exact funext fun n => funext (this n)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihr =>
    intro j
    suffices ∀ d j : ℕ, n-j = d → K n j = 0 from this _ _ rfl
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i he
      rcases lt_trichotomy n i with hni | hni | hni
      · exact hK hni
      · rw [←hni, hd]
      have left : mul P K n i = P n n * K n i := by
        unfold mul
        apply sum_eq_single_of_mem n (mem_range.mpr (by omega))
        intro k hk hne
        have hkn := mem_range.mp hk
        rw [ihr k (by omega), mul_zero]
      have right : mul K P n i = K n i * P i i := by
        unfold mul
        apply sum_eq_single_of_mem i (mem_range.mpr (by omega))
        intro k hk hne
        have hkn := mem_range.mp hk
        rcases lt_or_gt_of_ne hne with hki | hki
        · rw [hP hki, mul_zero]
        · rw [ih (n-k) (by omega) k rfl, zero_mul]
      have eq := hc.at_entry n i
      rw [left, right, mul_comm (K n i)] at eq
      exact Classical.byContradiction fun hne =>
        hni.ne' (hi (mul_right_cancel₀ hne eq))

theorem determined_by_diagonal (hP : Lower P) (hi : Function.Injective (diag P))
    (hK : Lower K) (hL : Lower L) (hc : Commutes P K) (gc : Commutes P L)
    (hd : diag K = diag L) : K = L := by
  apply sub_eq_zero.mp
  apply zero_of_diagonal hP hi _ (hc.sub_right gc)
  · intro n
    exact sub_eq_zero.mpr (congrFun hd n)
  · intro n j hj
    simp only [Pi.sub_apply, hK hj, hL hj, sub_self]

theorem commutant_abelian (hP : Lower P) (hi : Function.Injective (diag P))
    (hK : Lower K) (hL : Lower L) (hc : Commutes P K) (gc : Commutes P L) :
    Commutes K L := by
  apply determined_by_diagonal hP hi (hL.mul K) (hK.mul L)
    (hc.mul_right gc hP hK hL) (gc.mul_right hc hP hL hK)
  funext n
  rw [diag_mul hK, diag_mul hL, mul_comm]

end DeathKernels
