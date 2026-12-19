import ExteriorLifting.Annihilator

/-! Exactness in homogeneous components over a commutative base. -/
open ExteriorAlgebra

namespace ExteriorLifting.Rows

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (B : Rows R M)
variable {p q a b c : ExteriorAlgebra R M} {n : ℕ}

theorem kernel_left (h : B.F * q = B.G * p) (hp : p ∈ part R M (n + 1))
    (hq : q ∈ part R M (n + 1)) :
    ∃ a ∈ part R M n, ∃ b ∈ part R M n, ∃ c ∈ part R M n,
      p = B.F * a + B.G * b ∧ q = B.F * c - B.G * a := by
  exact ⟨_, Submodule.neg_mem _ (lower_mem B.v hq), _, lower_mem B.v hp, _,
    lower_mem B.u (lower_mem B.v (raise_mem B.g hq)), B.syzygy h⟩

theorem trace_free (a b c : ExteriorAlgebra R M) :
    B.F * (B.F * c - B.G * a) = B.G * (B.F * a + B.G * b) := by
  rw [mul_sub, B.left_zero, mul_add, B.right_zero, zero_sub, add_zero, ← mul_assoc, B.swap,
    neg_mul, neg_neg, mul_assoc]

/-- In even degree n the matrix acting on the column (F,G) has even
entries of degree n and trace zero. -/
theorem kernel (hn : Even n) (hp : p ∈ part R M (n + 1)) (hq : q ∈ part R M (n + 1)) :
    p * B.G + B.F * q = 0 ↔
      ∃ a ∈ part R M n, ∃ b ∈ part R M n, ∃ c ∈ part R M n,
        p = a * B.F + b * B.G ∧ q = c * B.F - a * B.G := by
  have ho : Odd (n+1) := by obtain ⟨k, hk⟩ := hn; exact ⟨k, by omega⟩
  rw [anticommute_odd B.g ho hp, add_comm, ← sub_eq_add_neg, sub_eq_zero]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, c, hc, he⟩ := B.kernel_left h hp hq
    refine ⟨a, ha, b, hb, c, hc, ?_⟩
    rw [commute_even B.f hn ha, commute_even B.g hn hb,
      commute_even B.f hn hc, commute_even B.g hn ha]
    exact he
  rintro ⟨a, ha, b, hb, c, hc, rfl, rfl⟩
  rw [commute_even B.f hn ha, commute_even B.g hn hb,
    commute_even B.f hn hc, commute_even B.g hn ha]
  exact B.trace_free a b c

theorem variation_exact (r : ℕ) :
    (∀ x ∈ part R M (2*r + 2), B.F * B.G * x = 0 ↔
      ∃ p ∈ part R M (2*r + 1), ∃ q ∈ part R M (2*r + 1), x = p * B.G + B.F * q) ∧
    (∀ p ∈ part R M (2*r + 1), ∀ q ∈ part R M (2*r + 1), p * B.G + B.F * q = 0 ↔
      ∃ a ∈ part R M (2*r), ∃ b ∈ part R M (2*r), ∃ c ∈ part R M (2*r),
        p = a * B.F + b * B.G ∧ q = c * B.F - a * B.G) :=
  ⟨fun _ hx => B.image ⟨r, rfl⟩ hx, fun _ hp _ hq => B.kernel (even_two_mul r) hp hq⟩

end ExteriorLifting.Rows
