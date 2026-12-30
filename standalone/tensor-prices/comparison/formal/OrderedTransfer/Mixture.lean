module

public import OrderedFibers
public import OrderedGluing.Sample
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Changing a law in a phase correlation

Each observation is drawn from a fixed reference law or frozen at a
specified point. The indicator of this choice is auxiliary and is
averaged out after taking the correlation bound.
-/

noncomputable section
namespace OrderedPhases.Power.Transfer

variable {X J D : Type} [Fintype X] (μ ν : Law X)
  (a : ℝ) (ha : 0 ≤ a) (h : ∀ x, a * ν.mass x ≤ μ.mass x)

def mixture : Law (Option X) where
  mass
    | none => a
    | some x => μ.mass x - a * ν.mass x
  nonneg
    | none => ha
    | some x => sub_nonneg.mpr (h x)
  total := by
    rw [Fintype.sum_option]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, μ.total, ν.total]
    ring

def select (c : Option X) (t _u : X) : X := c.getD t

theorem sample : Samples select ν μ (mixture μ ν a ha h) := by
  intro g
  simp only [average_const, select]
  simp only [average, Fintype.sum_option, mixture, Option.getD_none, Option.getD_some]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ν.total, Complex.ofReal_one, one_mul]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def branch (b : ℝ) : Option X → ℝ
  | none => b
  | some _ => 1

theorem mean_branch (b : ℝ) :
    avg (mixture μ ν a ha h) (branch b) = 1 - a * (1-b) := by
  rw [avg, Fintype.sum_option]
  simp only [mixture, branch, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum, μ.total, ν.total]
  ring

variable [Fintype J] (L : J → X → D) (q : X → Circle)

include ha h in
/-- A lower comparison of input masses gives the same comparison of deficits. -/
theorem gap : a * (1 - value L ν q) ≤ 1 - value L μ q := by
  have hp : value L μ q ≤ a * value L ν q + (1-a) := by
    have : Nonempty (J → D → Ball) := ⟨fun _ _ => neutral⟩
    apply ciSup_le
    intro f
    let F (x : X) := (q x : ℂ) * ∏ j, (f j (L j x)).val
    have hf (x : X) : ‖F x‖ ≤ 1 := by
      unfold F
      rw [norm_mul, Circle.norm_coe, one_mul, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (f j _).property)
    have he : payoff L μ q f = (a : ℂ) * payoff L ν q f +
        ∑ x, ((μ.mass x - a * ν.mass x : ℝ) : ℂ) * F x := by
      rw [payoff, payoff, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [F, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (test_le _ _ _ _) ha
    refine (norm_sum_le _ _).trans ?_
    have hs : 1-a = ∑ x, (μ.mass x - a * ν.mass x) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, μ.total, ν.total, mul_one]
    rw [hs]
    apply Finset.sum_le_sum
    intro x _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (h x))]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (h x)) (hf x)
  linarith

end OrderedPhases.Power.Transfer
