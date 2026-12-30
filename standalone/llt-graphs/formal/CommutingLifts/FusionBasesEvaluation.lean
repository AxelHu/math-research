module
public import CommutingLifts.FusionBasesBooleanTop
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs

/-!
# The top evaluation lands in every required translated power image
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionBases

open Finset
open scoped Classical

namespace TestBox

variable {R ι T : Type*} [CommRing R] {x : ι → R} [Fintype ι]

/-- The signed product on the separating edges divides the full product. -/
theorem factor (x : ι → R) (s t : Finset ι) :
    ∏ i ∈ separating s t, signed x s i ∣ ∏ i, x i := by
  refine dvd_trans ?_ (prod_dvd_prod_of_subset (separating s t) univ x
    (subset_univ _))
  apply prod_dvd_prod_of_dvd
  intro i hi
  unfold signed
  split <;> simp

theorem power_factor (h : ∀ i, (x i)^2 = 0) (s t : Finset ι)
    {k : ℕ} (hk : k ≤ (separating s t).card) :
    (height x s - height x t)^k ∣
      ((separating s t).card.factorial : R) * ∏ i, x i := by
  refine dvd_trans (pow_dvd_pow _ hk) ?_
  rw [signed_sum, highest (signed_square h s)]
  exact mul_dvd_mul_left _ (factor x s t)

theorem killed (h : ∀ i, (x i)^2 = 0) (s : Finset ι) :
    height x s * ∏ i, x i = 0 := by
  rw [height, sum_mul]
  exact sum_eq_zero fun j _ => kills h univ (mem_univ j)

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
  {H : T → Module.End K W} {S : T → Finset ι} {f : R →+ W}

def Intertwines (x : ι → R) (S : T → Finset ι) (H : T → Module.End K W)
    (f : R →+ W) : Prop := ∀ i y, H i (f y) = f (height x (S i) * y)

omit [Fintype ι] [CharZero K] in
theorem Intertwines.pows (hf : Intertwines x S H f) (i j : T) (y : R) (k : ℕ) :
    ((H i - H j)^k) (f y) = f ((height x (S i) - height x (S j))^k * y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.sub_apply, hf, hf,
      ← map_sub, ← sub_mul, ← mul_assoc, ← pow_succ']

omit [CharZero K] in
theorem Intertwines.joint (hf : Intertwines x S H f) (h : ∀ i, (x i)^2 = 0)
    (i : T) : H i (f (∏ a, x a)) = 0 := by
  rw [hf i, killed h, map_zero]

theorem Intertwines.image (hf : Intertwines x S H f) (h : ∀ i, (x i)^2 = 0)
    (i j : T) {k : ℕ} (hk : k ≤ (separating (S i) (S j)).card) :
    ∃ z, ((H i - H j)^k) z = f (∏ a, x a) := by
  obtain ⟨y, eq⟩ := power_factor h (S i) (S j) hk
  let c := (separating (S i) (S j)).card.factorial
  have hc : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine ⟨(c : K)⁻¹ • f y, ?_⟩
  rw [map_smul, hf.pows, ← eq, ← nsmul_eq_mul, map_nsmul]
  change (c : K)⁻¹ • c • f (∏ a, x a) = _
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hc, one_smul]

end TestBox

end FusionBases

end
end CommutingLifts
