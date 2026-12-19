import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.Tactic.NoncommRing

/-! Exterior degree and the two contractions used in the variation complex. -/
open ExteriorAlgebra

namespace ExteriorLifting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

abbrev part (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :=
  exteriorPower R n M

abbrev lower (u : Module.Dual R M) : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.contractLeft u

variable {n : ℕ} {x : ExteriorAlgebra R M}

theorem raise_mem (u : M) (hx : x ∈ part R M n) : ι R u * x ∈ part R M (n + 1) := by
  unfold part exteriorPower
  rw [pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hx

theorem lower_mul (u : Module.Dual R M) (v : M) (x : ExteriorAlgebra R M) :
    lower u (ι R v * x) = u v • x - ι R v * lower u x :=
  CliffordAlgebra.contractLeft_ι_mul u v x

theorem lower_mem (u : Module.Dual R M) (hx : x ∈ part R M (n + 1)) :
    lower u x ∈ part R M n := by
  induction n generalizing x with
  | zero =>
    unfold part exteriorPower at hx
    rw [pow_one] at hx
    obtain ⟨v, rfl⟩ := hx
    rw [part, exteriorPower, pow_zero]
    change CliffordAlgebra.contractLeft u (CliffordAlgebra.ι _ v) ∈ _
    rw [CliffordAlgebra.contractLeft_ι]
    exact Submodule.algebraMap_mem _
  | succ n ih =>
    unfold part exteriorPower at hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on (C := fun t => lower u t ∈ part R M (n+1)) hx ?_ ?_
    · rintro _ ⟨v, rfl⟩ y hy
      rw [lower_mul]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) (raise_mem v (ih hy))
    intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem commute_one (v : M) (hx : x ∈ part R M n) :
    x * ι R v = (-1 : ExteriorAlgebra R M)^n * (ι R v * x) := by
  induction n generalizing x with
  | zero =>
    unfold part exteriorPower at hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [pow_zero, one_mul, Algebra.commutes]
  | succ n ih =>
    unfold part exteriorPower at hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on
      (C := fun t => t * ι R v = (-1 : ExteriorAlgebra R M)^(n + 1) * (ι R v * t)) hx ?_ ?_
    · rintro y hy _ ⟨w, rfl⟩
      have swap : ι R w * ι R v = -(ι R v * ι R w) :=
        eq_neg_of_add_eq_zero_left (ι_add_mul_swap w v)
      rw [mul_assoc, swap, mul_neg, ← mul_assoc, ih hy, pow_succ', neg_one_mul]
      simp only [mul_assoc, neg_mul]
    intro a b ha hb
    rw [add_mul, ha, hb, mul_add, mul_add]

theorem commute_even (v : M) (hn : Even n) (hx : x ∈ part R M n) :
    x * ι R v = ι R v * x := by rw [commute_one v hx, hn.neg_one_pow, one_mul]

theorem anticommute_odd (v : M) (hn : Odd n) (hx : x ∈ part R M n) :
    x * ι R v = -(ι R v * x) := by rw [commute_one v hx, hn.neg_one_pow, neg_one_mul]

theorem lower_recover {u : Module.Dual R M} {f : M} (hu : u f = 1)
    (h : ι R f * x = 0) : ι R f * lower u x = x := by
  have hh := lower_mul u f x
  rw [h, map_zero, hu, one_smul] at hh
  exact (sub_eq_zero.mp hh.symm).symm

end ExteriorLifting
