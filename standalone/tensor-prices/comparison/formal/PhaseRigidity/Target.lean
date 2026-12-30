module

public import PhaseRigidity.Channel

@[expose] public section

/-!
# Equality on the diagonal labels

The target array is supported on codewords, and its squared norm on
the diagonal labels is the number of inputs. An equality of full arrays
gives a pointwise identity on exactly these labels.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor
open scoped ComplexConjugate Classical

variable {K D X : Type*} [Fintype K] [Fintype X] (R : K → X → D)
variable (g : X → ℂ)

def target (b : K → D) := expand (repeatRead R) g identity (duplicate b)

theorem target_on (hs : Function.Injective (word R)) (x : X) :
    target R g (word R x) = g x := by
  simp [target,expand_identity,hs.eq_iff]

theorem target_off {b : K → D} (hb : ¬ ∃ x, b = word R x) :
    target R g b = 0 := by
  push Not at hb
  simp [target,expand_identity,hb]

theorem target_bound (hs : Function.Injective (word R)) (hg : ∀ y, ‖g y‖ = 1)
    (b : K → D) : Complex.normSq (target R g b) ≤ 1 := by
  by_cases hb : ∃ x, b = word R x
  · obtain ⟨x,rfl⟩ := hb
    simp [target_on R g hs,Complex.normSq_eq_norm_sq,hg]
  simp [target_off R g hb]

theorem target_mass [Fintype D] [DecidableEq K] (hs : Function.Injective (word R))
    (hg : ∀ y, ‖g y‖ = 1) : ∑ b, Complex.normSq (target R g b) = ∑ _ : X, (1 : ℝ) := by
  have he (b : K → D) : Complex.normSq (target R g b) =
      ∑ x, if b = word R x then (1 : ℝ) else 0 := by
    by_cases hb : ∃ x, b = word R x
    · obtain ⟨x,rfl⟩ := hb
      simp [target_on R g hs,Complex.normSq_eq_norm_sq,hg,hs.eq_iff]
    rw [target_off R g hb]
    push Not at hb
    simp [hb]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

variable {R g} {U : Matrices (K × Bool) D} {f : X → ℂ}

theorem match_target
    (h : expand (repeatRead R) f U = expand (repeatRead R) g identity) (b : K → D) :
    ∑ x, f x * half R U true x b * half R U false x b = target R g b := by
  rw [← expand_pair,h,target]

/-- Each summand of the total overlap is bounded by an average of two
squares. The equality case pins down the full complex phase. -/
theorem scalar_bound (a b u v : ℂ) (ha : ‖a‖ = 1) (hb : Complex.normSq b ≤ 1) :
    2 * (a * u * v * conj b).re ≤ Complex.normSq u + Complex.normSq v ∧
    (2 * (a * u * v * conj b).re = Complex.normSq u + Complex.normSq v →
      a * u = b * conj v) := by
  have haa : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq,ha,one_pow]
  have h := Complex.normSq_sub (a*u) (b * conj v)
  rw [map_mul (starRingEnd ℂ),starRingEnd_self_apply,Complex.normSq_mul,haa,one_mul,
    Complex.normSq_mul,Complex.normSq_conj,
    show a*u*(conj b*v) = a*u*v*conj b by ring] at h
  have h₀ := Complex.normSq_nonneg (a*u - b*conj v)
  have h₁ := mul_le_mul_of_nonneg_right hb (Complex.normSq_nonneg v)
  constructor
  · linarith
  intro e
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  linarith

end PhaseRigidity
