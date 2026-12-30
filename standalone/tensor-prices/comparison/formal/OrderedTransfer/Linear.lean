module

public import OrderedTransfer.Freeze
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Linear dependence on the atom floor

When the two laws dominate one another by a and b, respectively,
the product a*b transfers a linear fraction of the deficit. This works
with different domination factors at every input.
-/

noncomputable section
namespace OrderedPhases.Power.Transfer

variable {I X J D : Type} [Fintype J] [Fintype X] (L : J → X → D)
  (ν : Law X) {θ : ℝ}

theorem tangent {v : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ θ) (hu : θ ≤ 1) :
    θ * (1-v) ≤ 1 - v ^ θ := by
  have h := rpow_one_add_le_one_add_mul_self (show -1 ≤ v-1 by linarith) ht hu
  rw [add_sub_cancel] at h
  linarith

theorem pointwise (μ : Law X) (q : X → Circle) (a b : ℝ)
    (ht : 0 ≤ θ) (hu : θ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ∀ x, b * μ.mass x ≤ ν.mass x) :
    1 - a * (1 - value L ν q ^ θ) ≤ 1 - (θ * (a*b)) * (1-value L μ q) := by
  have h₁ := gap ν μ b hb hd L q
  have h₂ := tangent (value_nonneg L ν q) ht hu
  have h := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₁ ht).trans h₂) ha
  apply sub_le_sub_left
  convert h using 1
  ring

variable [Fintype I] [DecidableEq I] (q : I → X → Circle)
  (μ : I → Law X) (a b : I → ℝ)

omit [Fintype I] [DecidableEq I] in
private theorem mixture_nonneg (i : I) (ha : ∀ j, 0 ≤ a j)
    (h₁ : ∀ j x, a j * ν.mass x ≤ (μ j).mass x) :
    0 ≤ 1 - a i * (1 - value L ν (q i) ^ θ) := by
  rw [← mean_branch (μ i) ν (a i) (ha i) (h₁ i)]
  apply avg_nonneg
  intro c
  cases c
  · exact Real.rpow_nonneg (value_nonneg _ _ _) _
  exact zero_le_one

theorem varying (ht : 0 ≤ θ) (hu : θ ≤ 1) (href : OnLaw L ν θ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h₁ : ∀ i x, a i * ν.mass x ≤ (μ i).mass x)
    (h₂ : ∀ i x, b i * (μ i).mass x ≤ ν.mass x) :
    joint L μ q ≤ ∏ i, (1 - (θ * (a i*b i)) * (1-value L (μ i) (q i))) := by
  refine (mixture_bound L ν θ q ht href μ a ha h₁).trans (Finset.prod_le_prod₀ ?_ ?_)
  · exact fun i _ => mixture_nonneg L ν q μ a i ha h₁
  exact fun i _ => pointwise L ν (μ i) (q i) (a i) (b i) ht hu (ha i) (hb i) (h₂ i)

theorem varying_exp (ht : 0 ≤ θ) (hu : θ ≤ 1) (href : OnLaw L ν θ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h₁ : ∀ i x, a i * ν.mass x ≤ (μ i).mass x)
    (h₂ : ∀ i x, b i * (μ i).mass x ≤ ν.mass x) :
    joint L μ q ≤ Real.exp (-(θ * ∑ i, (a i*b i) * (1-value L (μ i) (q i)))) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine (mixture_bound L ν θ q ht href μ a ha h₁).trans (Finset.prod_le_prod₀ ?_ ?_)
  · exact fun i _ => mixture_nonneg L ν q μ a i ha h₁
  intro i _
  refine (pointwise L ν (μ i) (q i) (a i) (b i) ht hu (ha i) (hb i) (h₂ i)).trans ?_
  rw [mul_assoc, sub_eq_add_neg, add_comm]
  exact Real.add_one_le_exp _

end OrderedPhases.Power.Transfer
