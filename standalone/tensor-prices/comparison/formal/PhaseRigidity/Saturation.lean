module

public import PhaseRigidity.Target

@[expose] public section

/-!
# Saturation forces support compatibility

Only the determinant of the first half is needed. Along every nonzero
product of first-half entries, saturation forces the second half to
be nonzero as well, and the output must be a codeword.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor
open scoped ComplexConjugate

private theorem tight {D X : Type*} [Fintype D] [Fintype X] (a b : X → D → ℝ)
    (hle : ∀ x z, a x z ≤ b x z)
    (he : ∑ x, ∑ z, a x z = ∑ x, ∑ z, b x z) (x : X) (z : D) : a x z = b x z := by
  have hf := (Finset.sum_eq_sum_iff_of_le (fun u _ =>
    Finset.sum_le_sum (fun t _ => hle u t))).mp he x (Finset.mem_univ x)
  exact (Finset.sum_eq_sum_iff_of_le (fun t _ => hle x t)).mp hf z (Finset.mem_univ z)

variable {K D X : Type*} [Fintype K] [Fintype D] [Fintype X]
variable {R : K → X → D} {f g : X → ℂ} {U : Matrices (K × Bool) D}

theorem saturation (hs : Function.Injective (word R)) (hf : ∀ x, ‖f x‖ = 1)
    (hg : ∀ y, ‖g y‖ = 1) (hu : Unitary U)
    (h : expand (repeatRead R) f U = expand (repeatRead R) g identity)
    (x : X) (b : K → D) :
    f x * half R U true x b = target R g b * conj (half R U false x b) := by
  classical
  let a (x : X) (b : K → D) :=
    2 * (f x * half R U true x b * half R U false x b * conj (target R g b)).re
  let c (x : X) (b : K → D) :=
    Complex.normSq (half R U true x b) + Complex.normSq (half R U false x b)
  have hle (y : X) (z : K → D) := scalar_bound (f y) (target R g z) (half R U true y z)
    (half R U false y z) (hf y) (target_bound R g hs hg z)
  apply (hle x b).2
  apply tight a c (fun y z => (hle y z).1) _ x b
  have ha (z : K → D) : ∑ y, a y z = 2 * Complex.normSq (target R g z) := by
    unfold a
    rw [← Finset.mul_sum,← Complex.re_sum,← Finset.sum_mul,match_target h,
      Complex.mul_conj,Complex.ofReal_re]
  have hc (y : X) : ∑ z, c y z = 2 * (1 : ℝ) := by
    unfold c
    rw [Finset.sum_add_distrib,half_norm R hu,half_norm R hu,two_mul]
  rw [Finset.sum_comm]
  simp_rw [ha,hc]
  rw [← Finset.mul_sum,← Finset.mul_sum,target_mass R g hs hg]

theorem common_support (hs : Function.Injective (word R)) (hf : ∀ x, ‖f x‖ = 1)
    (hg : ∀ y, ‖g y‖ = 1) (hu : Unitary U)
    (h : expand (repeatRead R) f U = expand (repeatRead R) g identity)
    {x : X} {b : K → D} (hne : half R U true x b ≠ 0) :
    half R U false x b ≠ 0 ∧ ∃ y, b = word R y := by
  have he := saturation hs hf hg hu h x b
  have h0 : f x * half R U true x b ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.mp (by rw [hf]; exact one_ne_zero)) hne
  rw [he] at h0
  constructor
  · intro hz
    rw [hz,map_zero,mul_zero] at h0
    exact h0 rfl
  by_contra hn
  rw [target_off R g hn,zero_mul] at h0
  exact h0 rfl

end PhaseRigidity
