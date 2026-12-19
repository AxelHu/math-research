import Mathlib.RingTheory.Ideal.Operations

/-! A filtered substitution step in Section 3. The hypothesis describes
injectivity of the initial parameter on each layer. There is no
separatedness or completeness assumption on the ambient ring. -/

namespace EllipticTraces
open Ideal

variable {R : Type*} [CommRing R] {I : Ideal R} {a b : R}

def RegularLayers (I : Ideal R) (a : R) : Prop :=
  ∀ n : ℕ, ∀ x ∈ I^n, a*x ∈ I^(n+1) → x ∈ I^(n+1)

theorem same_leading {x : R} {n : ℕ} (diff : b-a ∈ I) (hx : x ∈ I^n) :
    b*x - a*x ∈ I^(n+1) := by
  rw [← sub_mul, pow_succ']
  exact Ideal.mul_mem_mul diff hx

theorem strict_test (h : RegularLayers I a) (diff : b-a ∈ I) (n : ℕ) (x : R) :
    b*x ∈ I^n ↔ x ∈ I^n := by
  refine ⟨?_,fun hx => Ideal.mul_mem_left _ _ hx⟩
  induction n with
  | zero => simp
  | succ n ih =>
    intro step
    have hx := ih (Ideal.pow_le_pow_right (Nat.le_succ n) step)
    apply h n x hx
    have mem := (I^(n+1)).sub_mem step (same_leading diff hx)
    rwa [sub_sub_cancel] at mem

theorem strict (h : RegularLayers I a) (diff : b-a ∈ I) (n : ℕ) :
    Ideal.span {b} ⊓ I^n = Ideal.span {b} * I^n := by
  ext x
  rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨⟨y,rfl⟩,hy⟩
    exact ⟨y,(strict_test h diff n y).mp hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨dvd_mul_right b y,(strict_test h diff n y).mpr hy⟩

/-- The degree n relations after quotienting by b agree with those
obtained by multiplying the n-th layer by the parameter a. -/
theorem quotient_layer (h : RegularLayers I a) (diff : b-a ∈ I) (n : ℕ)
    {x : R} (hx : x ∈ I^n) :
    (∃ y, x-b*y ∈ I^(n+1)) ↔ ∃ y ∈ I^n, x-a*y ∈ I^(n+1) := by
  constructor
  · rintro ⟨y,hy⟩
    have hy' : y ∈ I^n := by
      apply (strict_test h diff n y).mp
      have mem := (I^n).sub_mem hx (Ideal.pow_le_pow_right (Nat.le_succ n) hy)
      rwa [sub_sub_cancel] at mem
    refine ⟨y,hy',?_⟩
    have mem := (I^(n+1)).add_mem hy (same_leading diff hy')
    rwa [sub_add_sub_cancel] at mem
  · rintro ⟨y,hy,member⟩
    have mem := (I^(n+1)).sub_mem member (same_leading diff hy)
    exact ⟨y,by rwa [sub_sub_sub_cancel_right] at mem⟩

end EllipticTraces
