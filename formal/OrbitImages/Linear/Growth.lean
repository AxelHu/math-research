import OrbitImages.Linear.Action
import Mathlib.Tactic.NormNum

/-! The elementary no-small-powers estimate on an invariant subspace.
Iterating the squaring estimate uses only an Archimedean bound. -/

namespace OrbitLinear.Action

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Action G E)

theorem doubling (g : G) (h : ∀ y ∈ A.fixed, ‖A.app g y - y‖ ≤ ‖y‖ / 2)
    {x : E} (hx : x ∈ A.fixed) :
    3 * ‖A.app g x - x‖ ≤ 2 * ‖A.app (g*g) x - x‖ := by
  let d := A.app g x - x
  have hd : d ∈ A.fixed := A.fixed.sub_mem (A.invariant hx g) hx
  have hh := h d hd
  have e : (A.app (g*g) x - x) - (A.app g d - d) = (2:ℝ) • d := by
    dsimp [d]
    rw [A.mul, map_sub, two_smul]
    abel
  have htriangle := norm_sub_le (A.app (g*g) x - x) (A.app g d - d)
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at htriangle
  change 3 * ‖d‖ ≤ _
  linarith

theorem trivial_of_small_powers (g : G)
    (h : ∀ n : ℕ, ∀ y ∈ A.fixed, ‖A.app (g^n) y - y‖ ≤ ‖y‖ / 2)
    {x : E} (hx : x ∈ A.fixed) : A.app g x = x := by
  let d := ‖A.app g x - x‖
  have nonneg : 0 ≤ d := norm_nonneg _
  have hg (k : ℕ) : (k + 2 : ℝ) * d ≤ 2 * ‖A.app (g^(2^k)) x - x‖ := by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      have hb := A.doubling (g^(2^k)) (h (2^k)) hx
      rw [pow_succ, pow_mul, sq, Nat.cast_succ]
      have hkd : 0 ≤ (k:ℝ) * d := mul_nonneg (Nat.cast_nonneg _) nonneg
      linarith
  by_contra he
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  obtain ⟨k, hk⟩ := exists_nat_gt (‖x‖ / d)
  have hlt := (div_lt_iff₀ hd).1 hk
  linarith [hg k, h (2^k) x hx]

end OrbitLinear.Action
