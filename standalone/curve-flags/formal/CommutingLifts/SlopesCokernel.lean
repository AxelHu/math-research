module
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# A finite-jet proof that a high-order tail preserves the probe image
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Slopes

section Ring

variable {R : Type*} [Ring R] {W J F : R}

lemma factor_powers (h : Commute W J) (n : ℕ) :
    ∃ G : R, W ^ n - J ^ n = (W - J) * G ∧ Commute W G := by
  induction n with
  | zero => exact ⟨0, by simp, Commute.zero_right _⟩
  | succ n ih =>
    obtain ⟨G, hf, hc⟩ := ih
    refine ⟨G * W + J ^ n, ?_, (hc.mul_right (Commute.refl W)).add_right (h.pow_right n)⟩
    rw [mul_add, ← mul_assoc, ← hf, sub_mul, sub_mul, (h.pow_right n).eq,
        ← pow_succ' J, ← pow_succ W]
    abel


/-- No commutation of J with the perturbation F is required. For a probe,
W acts by the uniformizer and J is the constant matrix of the other germ. -/
theorem tail_unit {n : ℕ} (hW : IsNilpotent W) (hJ : J ^ n = 0)
    (hc : Commute W J) (hf : Commute W F) :
    ∃ E : R, IsUnit E ∧ W - J + W ^ (n + 1) * F = (W - J) * E := by
  obtain ⟨G, hg, c⟩ := factor_powers hc n
  rw [hJ, sub_zero] at hg
  refine ⟨1 + W * (G * F), (Commute.isNilpotent_mul_right (c.mul_right hf) hW).isUnit_one_add, ?_⟩
  rw [pow_succ, hg, mul_add, mul_one, ← mul_assoc W G, c.eq]
  simp only [mul_assoc]

end Ring


open Module

/-- The cokernel upstairs can be divided by any further submodule N.
We never assume that the correcting automorphism preserves N. -/
theorem probe_cokernel {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W J F : End K V} {n : ℕ} (hW : IsNilpotent W) (hJ : J ^ n = 0)
    (hc : Commute W J) (hf : Commute W F) (N : Submodule K V) :
    LinearMap.range (W - J + W ^ (n + 1) * F) ⊔ N = LinearMap.range (W - J) ⊔ N := by
  obtain ⟨E, hu, he⟩ := tail_unit hW hJ hc hf
  have h : LinearMap.range E = ⊤ :=
    LinearMap.range_eq_top.mpr ((End.isUnit_iff E).mp hu).surjective
  rw [he]
  exact congrArg (· ⊔ N) (LinearMap.range_comp_of_range_eq_top (W - J) h)

end Slopes

end
end CommutingLifts
