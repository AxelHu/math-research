import ResonantClocks.Rank
import Mathlib.Tactic.Linarith

/-!
Algebraic part of calendar restoration. The auxiliary kernel V can
mix the observation with the calendar axes arbitrarily. The rank of
a joint reading charges the calendar and the restriction separately.
-/

namespace ProductFibres
open Module Submodule ResonantClocks

variable {K E F G : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]

/-- When the same correction is decoded, the ambiguity is exactly
controlled by the intersection with the horizontal subspace. -/
theorem restored_translation (V : Submodule K E) (calendar : E →ₗ[K] G)
    (read : E →ₗ[K] F) (h : V ⊓ calendar.ker ≤ read.ker)
    (x y u v : E) (hv : x - y ∈ V) (hc : calendar x = calendar y)
    (he : read u = read v) : read (x + u) = read (y + v) := by
  have h1 : x - y ∈ (V ⊓ calendar.ker : Submodule K E) :=
    ⟨hv, LinearMap.mem_ker.mpr (by rw [map_sub, hc, sub_self])⟩
  have h2 := LinearMap.mem_ker.mp (h h1)
  rw [map_sub, sub_eq_zero] at h2
  rw [map_add, map_add, he, h2]

/-- Cut correction: first put back the omitted bank sum, then remove
the unfinished part of the terminal block. -/
theorem cut_correction (V : Submodule K E) (calendar : E →ₗ[K] G)
    (read : E →ₗ[K] F) (h : V ⊓ calendar.ker ≤ read.ker)
    (x y bank bank' tail tail' : E) (hv : x - y ∈ V)
    (hc : calendar x = calendar y) (he : read bank = read bank')
    (hf : read tail = read tail') :
    read (x + bank - tail) = read (y + bank' - tail') := by
  rw [map_sub, map_sub, restored_translation V calendar read h x y bank bank' hv hc he, hf]

variable [FiniteDimensional K E]

theorem joint_rank (V : Submodule K E) (P : E →ₗ[K] F) (calendar : E →ₗ[K] G) :
    finrank K (V.map (P.prod calendar)) =
      finrank K ((V ⊓ calendar.ker : Submodule K E).map P) + finrank K (V.map calendar) := by
  have hi := restricted_rank_nullity (P.prod calendar) V
  have hj := restricted_rank_nullity P (V ⊓ calendar.ker)
  have hk := restricted_rank_nullity calendar V
  have he : (V ⊓ calendar.ker : Submodule K E) ⊓ P.ker = V ⊓ (P.prod calendar).ker := by
    ext x
    simp only [mem_inf, LinearMap.mem_ker, LinearMap.prod_apply, Pi.prod, Prod.mk_eq_zero]
    tauto
  rw [he] at hj
  omega

/-- The three cases in the joint dimension lower bound. -/
theorem joint_price {u v : ℕ} {p q d e : ℝ} (hd : d < 1) (hp : 0 ≤ p)
    (cost : q - e ≤ p) (invisible : u = 0 → 1 + d + e < q)
    (horizontal : v = 0 → d ≤ p) : 1 + d ≤ ((u+v : ℕ) : ℝ) + p := by
  rw [Nat.cast_add]
  by_cases hu : u = 0
  · have hq := invisible hu
    linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu
  by_cases hv : v = 0
  · linarith [horizontal hv, Nat.cast_nonneg (α := ℝ) v]
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hv
  linarith

end ProductFibres
