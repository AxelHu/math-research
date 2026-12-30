module

public import PhaseRigidity.Adjoint

@[expose] public section

/-!
# Pointwise bounds and the global normalization

Each coefficient of a transformed doubled array on a diagonal label
has modulus at most one. Applying this in both directions forces the
global ratio to have modulus one, without an equal-size assumption.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Tensor
open scoped ComplexConjugate

variable {K D X Y : Type*} [Fintype K] [Fintype D] [Fintype X] [Fintype Y]
variable {R : K → X → D} {S : K → Y → D} {f : X → ℂ} {g : Y → ℂ} {c : ℂ}

omit [Fintype X] in
theorem dual_expansion [DecidableEq K] (R : K → X → D) (hs : Function.Injective (word S))
    (g : Y → ℂ) (U : Matrices (K × Bool) D) (x : X) :
    expand (repeatRead S) g (adjoint U) (duplicate (word R x)) =
      ∑ b, target S g b * conj (half R U true x b) * conj (half R U false x b) := by
  rw [expand_pair]
  apply Fintype.sum_of_injective _ hs
  · intro b hb
    have h : ¬ ∃ y, b = word S y := fun ⟨y,hy⟩ => hb ⟨y,hy.symm⟩
    rw [target_off S g h,zero_mul,zero_mul]
  intro y
  simp only [target_on S g hs,half,map_prod,word,adjoint]

omit [Fintype X] in
theorem dual_bound (R : K → X → D) (hs : Function.Injective (word S)) (hg : ∀ y, ‖g y‖ = 1)
    {U : Matrices (K × Bool) D} (hu : Unitary U) (x : X) :
    ‖expand (repeatRead S) g (adjoint U) (duplicate (word R x))‖ ≤ 1 := by
  classical
  rw [dual_expansion R hs]
  refine (norm_sum_le _ _).trans ?_
  have h (a u v : ℂ) (ha : Complex.normSq a ≤ 1) :
      ‖a * conj u * conj v‖ ≤ (Complex.normSq u + Complex.normSq v) / 2 := by
    rw [Complex.normSq_eq_norm_sq] at ha
    have ha' : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a]
    rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    have he := mul_le_mul_of_nonneg_right ha' (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  refine (Finset.sum_le_sum (fun b _ => h _ _ _ (target_bound S g hs hg b))).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib,half_norm R hu,half_norm R hu]
  norm_num

theorem Transfer.le_one [Nonempty Y] (h : Transfer (repeatRead R) (repeatRead S) f g c)
    (hr : Function.Injective (word R)) (hs : Function.Injective (word S))
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ y, ‖g y‖ = 1) : ‖c‖ ≤ 1 := by
  obtain ⟨U,hu,he⟩ := h
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hh := dual_bound S hr hf (adjoint_unitary hu) y
  rw [adjoint_adjoint,he] at hh
  change ‖c * target S g (word S y)‖ ≤ 1 at hh
  rwa [target_on S g hs,norm_mul,hg,mul_one] at hh

theorem Transfer.norm_eq_one [Nonempty X] [Nonempty Y]
    (h : Transfer (repeatRead R) (repeatRead S) f g c) (hc : c ≠ 0)
    (hr : Function.Injective (word R)) (hs : Function.Injective (word S))
    (hf : ∀ x, ‖f x‖ = 1) (hg : ∀ y, ‖g y‖ = 1) : ‖c‖ = 1 := by
  have h' := (h.symm hc).le_one hs hr hg hf
  rw [norm_inv,inv_le_one₀ (norm_pos_iff.mpr hc)] at h'
  exact le_antisymm (h.le_one hr hs hf hg) h'

end PhaseRigidity
