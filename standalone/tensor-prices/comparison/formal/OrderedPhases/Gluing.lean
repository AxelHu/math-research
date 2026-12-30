module

public import OrderedPhases.Loss

@[expose] public section

/-!
# Quantitative consequence of following one word

This module treats the combinatorial gluing theorem as an explicit
input. The input supplies a terminal experiment with no players,
the transported alternating word, an atom bound and the correlation
inequality. No assertion about decay is included in that input.
-/

noncomputable section

namespace OrderedPhases.Power

variable {X J D : Type} [Fintype X] [Fintype J] (L : J → X → D)

/-- Following w through T gluings, uniformly in the number of inputs,
their phases and all their laws. The terminal space is allowed to
retain distinct challenges with the same visible questions. -/
def Glues (w : Word X) (T : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle)
    (τ : ℝ), 0 < τ → (∀ i x, τ ≤ (μ i).mass x) →
    ∃ (Y : Type) (_ : Fintype Y) (ν : I → Law Y) (Z : I → Y → Circle) (v : Word Y),
      v.length = w.length ∧ (∀ i, readWord (Z i) v = readWord (q i) w) ∧
      (∀ i y, τ^(2^T) ≤ (ν i).mass y) ∧
      joint L μ q ^ (2^T) ≤ ∏ i, ‖mean (ν i) (Z i)‖

def Gluing : Prop := ∀ w : Word X, Cancels L w → ∃ T, Glues L w T

def cost (τ : ℝ) (w : Word X) (T : ℕ) :=
  rows w ^ 2 * ((2^T : ℕ) : ℝ) / τ^(2^T)

omit [Fintype X] in
theorem cost_nonneg {τ : ℝ} (hτ : 0 < τ) (w : Word X) (T : ℕ) : 0 ≤ cost τ w T := by
  unfold cost
  positivity

variable {I : Type} [Fintype I]

theorem loss_prod {b : I → ℝ} (hb : ∀ i, 0 < b i) :
    loss (∏ i, b i) = ∑ i, loss (b i) := by
  simp only [loss,Real.log_prod (fun i _ => (hb i).ne'),Finset.sum_neg_distrib]

theorem losses_of_power {b : I → ℝ} {B : ℝ} {k : ℕ} (hB : 0 < B)
    (hb : ∀ i, 0 < b i) (h : B ^ k ≤ ∏ i, b i) :
    ∑ i, loss (b i) ≤ k * loss B := by
  rw [← loss_prod hb,loss,loss,mul_neg,← Real.log_pow]
  exact neg_le_neg (Real.log_le_log (pow_pos hB k) h)

variable [DecidableEq I] (μ : I → Law X) (q : I → X → Circle)

/-- Every word can be used on all the inputs, regardless of which
word detects each individual phase most strongly. -/
theorem one_word {w : Word X} {T : ℕ} (hg : Glues L w T)
    {τ : ℝ} (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x)
    (hB : 0 < joint L μ q) :
    ∑ i, defect (q i) w ≤ cost τ w T * loss (joint L μ q) := by
  obtain ⟨Y,hy,ν,Z,v,hl,he,hν,hj⟩ := hg I μ q τ ht hm
  have hp (i : I) : 0 < ‖mean (ν i) (Z i)‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (fun hn => ?_)
    have hb := (pow_pos hB (2^T)).trans_le hj
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hn.symm] at hb
    exact lt_irrefl _ hb
  have h (i : I) : τ^(2^T) * defect (q i) w ≤ rows w ^ 2 * loss ‖mean (ν i) (Z i)‖ := by
    simpa only [defect,rows,he,hl] using terminal_loss (ν i) (Z i) (pow_pos ht _) (hν i) (hp i) v
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum,← Finset.mul_sum] at hh
  rw [cost,div_mul_eq_mul_div,le_div_iff₀' (pow_pos ht _),mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left (losses_of_power hB hp hj) (sq_nonneg _))

end OrderedPhases.Power
