module

public import OrderedFaces.Profile

@[expose] public section

/-!
# From one law on each circuit to varying input laws

The reference exponents need not agree. Every nonempty face
contributes its mass share divided by the corresponding loss scale.
-/

noncomputable section
namespace OrderedPhases.Power.Faces

open Transfer

variable {X J D I : Type} [Fintype X] [DecidableEq X] [Fintype J]
  (L : J → X → D) (S : Finset (Face X))

def References : Prop :=
  ∀ A ∈ S, ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ OnLaw L (flat A) θ

private theorem small (μ : Law X) (A : Face X) : share μ A ≤ 1 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => share_le μ A x)
  rwa [← Finset.mul_sum, (flat A).total, mul_one, μ.total] at h

variable [Fintype I] [DecidableEq I]
  (μ : I → Law X) (q : I → X → Circle)

theorem split_exp (A : Face X) {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1)
    (h : OnLaw L (flat A) θ) :
    joint L μ q ≤ Real.exp (-(θ * ∑ i, part L (μ i) (q i) A)) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hs := mixture_bound L (flat A) θ q ht.le h μ (fun i => share (μ i) A)
    (fun i => share_nonneg _ _) (fun i => share_le _ _)
  refine hs.trans (Finset.prod_le_prod₀ ?_ ?_)
  · intro i _
    have hn := Real.rpow_nonneg (value_nonneg L (flat A) (q i)) θ
    exact sub_nonneg.mpr ((mul_le_of_le_one_right (share_nonneg _ _)
      (sub_le_self _ hn)).trans (small _ _))
  intro i _
  have hl := tangent (value_nonneg L (flat A) (q i)) ht.le hu
  have ht' := mul_le_mul_of_nonneg_left hl (share_nonneg (μ i) A)
  rw [mul_left_comm] at ht'
  refine (sub_le_sub_left ht' _).trans ?_
  rw [sub_eq_add_neg, add_comm]
  exact Real.add_one_le_exp _

theorem profiles (h : References L S) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle),
    0 < joint L μ q → ∑ i, profile L S (μ i) (q i) ≤ C * loss (joint L μ q) := by
  choose θ ht hu href using fun A : S => h A A.property
  refine ⟨∑ A : S, (θ A)⁻¹, Finset.sum_nonneg (fun A _ => (inv_pos.mpr (ht A)).le), ?_⟩
  intro K _ _ ν z hB
  have bound (A : S) :
      ∑ i, part L (ν i) (z i) A ≤ (θ A)⁻¹ * loss (joint L ν z) := by
    have hl := Real.log_le_log hB (split_exp L ν z A (ht A) (hu A) (href A))
    rw [Real.log_exp] at hl
    rw [le_inv_mul_iff₀ (ht A)]
    exact le_neg.mpr hl
  have ht' := Finset.sum_le_sum (s := Finset.univ) (fun A _ => bound A)
  rw [← Finset.sum_mul, Finset.sum_comm] at ht'
  refine le_trans ?_ ht'
  refine Finset.sum_le_sum fun i _ => ?_
  exact (Finset.sum_attach S (fun A => part L (ν i) (z i) A)).ge

end OrderedPhases.Power.Faces
