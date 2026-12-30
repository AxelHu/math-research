module
public import PriceImaginary.Missing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Missing-column recovery for rotations and reflections

The parameter w labels the cyclic evaluation group of order 2sk.
The row labels are distinct k-th roots of unity. For the affine family
all polynomials here are written after clearing the fractional-linear
change of variable. The conclusion is equality at w=1, i.e. equality
of leading coefficients in the original coordinates.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Finset Polynomial

variable {K H : Type*} [Field K] [Fintype H] {k : ℕ}

/-- Fourier inversion with the roots indexed by an arbitrary finite type. -/
theorem invert_modes (z : H → K) (hz : Function.Injective z)
    (hz₀ : ∀ i, z i ≠ 0) (hz₁ : ∀ i, z i ^ k = 1) (hk : (k : K) ≠ 0)
    (a : H → K) (h : ∀ j < k, ∑ i, (z i)⁻¹ ^ j * a i = 0) (l : H) : a l = 0 := by
  classical
  have he : ∑ j ∈ range k, ∑ i, (z l / z i) ^ j * a i = 0 := by
    apply sum_eq_zero
    intro j hj
    simp_rw [div_eq_mul_inv, mul_pow, mul_assoc, ← mul_sum]
    rw [h j (mem_range.mp hj), mul_zero]
  rw [sum_comm, sum_eq_single_of_mem l (mem_univ _)] at he
  · simp only [div_self (hz₀ l), one_pow, one_mul, sum_const, card_range, nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hk
  · intro i _ hi
    have hne : z l / z i ≠ 1 := by
      rw [Ne, div_eq_iff_mul_eq (hz₀ i), one_mul]
      exact fun e => hi (hz e)
    have hzero := mul_geom_sum (z l / z i) k
    rw [div_pow, hz₁, hz₁, div_one, sub_self] at hzero
    rw [← sum_mul, (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne), zero_mul]

/-- Polynomial transform along the rows. -/
noncomputable def mode (z : H → K) (P : H → K[X]) (j : ℕ) : K[X] :=
  ∑ i, C (z i ^ j) * P i

theorem mode_degree (z : H → K) (P : H → K[X]) (j : ℕ) {d : ℕ}
    (hp : ∀ i, (P i).natDegree ≤ d) : (mode z P j).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hp i)

theorem eval_mode (z : H → K) (P : H → K[X]) (j : ℕ) (w : K) :
    (mode z P j).eval w = ∑ i, z i ^ j * (P i).eval w := by
  simp [mode, eval_finsetSum]

private theorem move_mode (a b : H → K) (P Q : H → K[X]) (w : K) (j s : ℕ)
    (π : Equiv.Perm H) (hp : ∀ i, (P i).eval w = (Q (π i)).eval w)
    (hm : ∀ i, a i = w ^ s * b (π i)) :
    (mode a P j).eval w = w ^ (s * j) * (mode b Q j).eval w := by
  rw [eval_mode, eval_mode, mul_sum]
  apply Fintype.sum_equiv π
  intro i
  rw [hp, hm, mul_pow, pow_mul, mul_assoc]

variable {G : Type*} [Group G] [Fintype G]

/-- Recover the whole missing column, including its precise matching,
from the remaining affine columns. All equalities are field equalities.
The two implications encode, respectively, the rotation and reflection
used at that particular column. -/
theorem affine_missing (w : G →* K) (g : G) {s : ℕ}
    (hw : orderOf (w g) = 2 * (s * k)) (hc : Fintype.card G = 2 * (s * k))
    (hd : 2 * s + 1 < s * k) (h₂ : (2 : K) ≠ 0) (hk : (k : K) ≠ 0)
    (z : H → K) (hz : Function.Injective z) (hz₀ : ∀ i, z i ≠ 0) (hz₁ : ∀ i, z i ^ k = 1)
    (r : K) (hr : r ≠ 0) (P Q : H → K[X])
    (hp : ∀ i, (P i).natDegree ≤ 2 * s) (hq : ∀ i, (Q i).natDegree ≤ 2 * s)
    (π : G → Equiv.Perm H)
    (rot : ∀ u, u ≠ 1 → w u ^ (s * k) = 1 → ∀ i, z (π u i) = z i * w u ^ s)
    (ref : ∀ u, u ≠ 1 → w u ^ (s * k) = -1 → ∀ i, z i * w u ^ s * z (π u i) = r)
    (hmatch : ∀ u, u ≠ 1 → ∀ i, (P i).eval (w u) = (Q (π u i)).eval (w u))
    (l : H) : (P l).eval 1 = (Q l).eval 1 := by
  let a := fun i => (z i)⁻¹
  let b := fun i => z i / r
  apply sub_eq_zero.mp
  apply invert_modes z hz hz₀ hz₁ hk (fun i => (P i).eval 1 - (Q i).eval 1) _ l
  intro j _
  let p := mode a P j
  let q := mode a Q j
  let t := mode b Q j
  have dp := mode_degree a P j hp
  have dq := mode_degree a Q j hq
  have dt := mode_degree b Q j hq
  have hrel : ∀ u : G, u ≠ 1 →
      (C 2 * p).eval (w u) = w u ^ (s * j) * (q + t).eval (w u) +
        w u ^ (s * j + s * k) * (q - t).eval (w u) := by
    intro u hu
    have hs : (w u ^ (s * k)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hc, ← map_pow, pow_card_eq_one, map_one]
    rw [eval_mul, eval_C, eval_add, eval_sub, pow_add]
    rcases sq_eq_one_iff.mp hs with he | he
    · have hmove : p.eval (w u) = w u ^ (s * j) * q.eval (w u) := by
        apply move_mode a a P Q _ _ _ (π u) (hmatch u hu)
        intro i
        have hn : w u ≠ 0 := ((Group.isUnit u).map w).ne_zero
        dsimp only [a]
        rw [rot u hu he]
        field_simp
      rw [hmove, he]
      ring
    · have hmove : p.eval (w u) = w u ^ (s * j) * t.eval (w u) := by
        apply move_mode a b P Q _ _ _ (π u) (hmatch u hu)
        intro i
        have heq := ref u hu he i
        have hzi := hz₀ i
        dsimp only [a, b]
        field_simp
        linear_combination -heq
      rw [hmove, he]
      ring
  have he := recover_three_bands w g hw hd (s * j) (C 2 * p) (q + t) (q - t)
    ((natDegree_C_mul_le ..).trans dp)
    ((natDegree_add_le ..).trans (max_le dq dt))
    ((natDegree_sub_le ..).trans (max_le dq dt)) hrel
  rw [eval_mul, eval_C, eval_add, eval_sub] at he
  have heq : p.eval 1 = q.eval 1 := by
    apply mul_left_cancel₀ h₂
    rw [he]
    ring
  simp_rw [mul_sub, sum_sub_distrib]
  rw [sub_eq_zero]
  simpa only [p, q, a, eval_mode] using heq

end PhasePrices.Imaginary
