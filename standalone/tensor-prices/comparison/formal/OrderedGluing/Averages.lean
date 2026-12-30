module

public import OrderedGluing.Variance

@[expose] public section

/-!
# Finite laws and averages

Elementary identities for manipulating independent random choices.
-/

noncomputable section
open scoped ComplexConjugate

namespace OrderedPhases.Power

variable {X Y I : Type} [Fintype X] [Fintype Y] (μ : Law X) (ν : Law Y)

def avg (g : X → ℝ) := ∑ x, μ.mass x * g x

theorem avg_const (a : ℝ) : avg μ (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul, μ.total, one_mul]

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg μ f ≤ avg μ g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (μ.nonneg x))

theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg μ f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (h x))

theorem average_const (a : ℂ) : average μ (fun _ => a) = a := by
  rw [average, ← Finset.sum_mul, ← Complex.ofReal_sum, μ.total, Complex.ofReal_one, one_mul]

theorem average_conj (f : X → ℂ) :
    conj (average μ f) = average μ (fun x => conj (f x)) := by
  simp only [average, map_sum, map_mul, Complex.conj_ofReal]

theorem average_swap (f : X → Y → ℂ) :
    average μ (fun x => average ν (f x)) = average ν (fun y => average μ (fun x => f x y)) := by
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  exact Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)

theorem average_mul (f : X → ℂ) (a : ℂ) :
    average μ f * a = average μ (fun x => f x * a) := by
  simp only [average, Finset.sum_mul, mul_assoc]

theorem mul_average (a : ℂ) (f : X → ℂ) :
    a * average μ f = average μ (fun x => a * f x) := by
  simp only [average, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem average_norm (f : X → ℂ) : ‖average μ f‖ ≤ avg μ (fun x => ‖f x‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.nonneg _)]
  exact le_rfl

variable [Fintype I] [DecidableEq I] (ρ : I → Law X)

theorem average_prod (g : I → X → ℂ) :
    average (jointLaw ρ) (fun x => ∏ i, g i (x i)) = ∏ i, average (ρ i) (g i) := by
  unfold average
  rw [Fintype.prod_sum (fun i x => ((ρ i).mass x : ℂ) * g i x)]
  simp only [jointLaw, Finset.prod_mul_distrib, Complex.ofReal_prod]

theorem avg_prod (g : I → X → ℝ) :
    avg (jointLaw ρ) (fun x => ∏ i, g i (x i)) = ∏ i, avg (ρ i) (g i) := by
  unfold avg
  rw [Fintype.prod_sum (fun i x => (ρ i).mass x * g i x)]
  simp only [jointLaw, Finset.prod_mul_distrib]

end OrderedPhases.Power
