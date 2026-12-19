import ExteriorLifting.Contractions

/-! Split the annihilator of a product by two contractions. The module
need not be free away from the displayed pair of vectors. -/
open ExteriorAlgebra

namespace ExteriorLifting

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

structure Rows (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] where
  f : M
  g : M
  u : Module.Dual R M
  v : Module.Dual R M
  uf : u f = 1
  vg : v g = 1
  vf : v f = 0

namespace Rows

variable (B : Rows R M) {x p q : ExteriorAlgebra R M} {n : ℕ}

abbrev F := ι R B.f
abbrev G := ι R B.g

theorem swap : B.F * B.G = -(B.G * B.F) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)

theorem left_zero (x : ExteriorAlgebra R M) : B.F * (B.F * x) = 0 := by
  rw [← mul_assoc, ι_sq_zero, zero_mul]

theorem right_zero (x : ExteriorAlgebra R M) : B.G * (B.G * x) = 0 := by
  rw [← mul_assoc, ι_sq_zero, zero_mul]

theorem split (h : B.F * B.G * x = 0) :
    x = B.F * lower B.u (lower B.v (B.G * x)) + B.G * lower B.v x := by
  have eq : B.F * lower B.v (B.G * x) = 0 := by
    have hz := lower_mul B.v B.f (B.G * x)
    rw [B.vf, zero_smul, zero_sub] at hz
    rw [← mul_assoc, h, map_zero] at hz
    exact neg_eq_zero.mp hz.symm
  rw [lower_recover B.uf eq, lower_mul, B.vg, one_smul, sub_add_cancel]

theorem kill (p q : ExteriorAlgebra R M) :
    B.F * B.G * (B.F * q - B.G * p) = 0 := by
  have hx : B.F * B.G * (B.F * q) = 0 := by
    rw [B.swap, neg_mul, mul_assoc, B.left_zero, mul_zero, neg_zero]
  rw [mul_sub, hx, mul_assoc, B.right_zero, mul_zero, sub_zero]

/-- The image of the derivative in a fixed even exterior degree. -/
theorem image (ho : Odd (n + 1)) (hx : x ∈ part R M (n + 1 + 1)) :
    B.F * B.G * x = 0 ↔ ∃ p ∈ part R M (n + 1), ∃ q ∈ part R M (n + 1),
      x = p * B.G + B.F * q := by
  constructor
  · intro h
    refine ⟨-lower B.v x, Submodule.neg_mem _ (lower_mem _ hx),
      lower B.u (lower B.v (B.G * x)), lower_mem _ (lower_mem _ (raise_mem _ hx)), ?_⟩
    rw [neg_mul, anticommute_odd B.g ho (lower_mem B.v hx), neg_neg, add_comm]
    exact B.split h
  rintro ⟨p, hp, q, _, rfl⟩
  rw [anticommute_odd B.g ho hp, add_comm, ← sub_eq_add_neg]
  exact B.kill p q

theorem syzygy (h : B.F * q = B.G * p) :
    p = B.F * (-lower B.v q) + B.G * lower B.v p ∧
    q = B.F * lower B.u (lower B.v (B.G * q)) - B.G * (-lower B.v q) := by
  have hz : B.F * B.G * q = 0 := by
    rw [B.swap, neg_mul, mul_assoc, h, B.right_zero, neg_zero]
  constructor
  · have he := congrArg (lower B.v) h
    rw [lower_mul, lower_mul, B.vg, B.vf, one_smul, zero_smul] at he
    rw [mul_neg, ← zero_sub, he, sub_add_cancel]
  rw [mul_neg, sub_neg_eq_add]
  exact B.split hz

end Rows
end ExteriorLifting
