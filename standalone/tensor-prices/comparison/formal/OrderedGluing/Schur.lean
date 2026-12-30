module

public import OrderedGluing.Averages

@[expose] public section

/-!
# A product bound for a two-block test

The quantity energy is the mean absolute inner product of two
columns of the phase matrix. It factors on product matrices.
-/

noncomputable section
open scoped ComplexConjugate

namespace OrderedPhases.Power

variable {X Y I : Type} [Fintype X] [Fintype Y]
  (μ : Law X) (ν : Law Y) (A : X → Y → ℂ)

def gram (y z : Y) := average μ (fun x => A x y * conj (A x z))

def energy := avg ν (fun y => avg ν (fun z => ‖gram μ A y z‖))

theorem energy_nonneg : 0 ≤ energy μ ν A :=
  avg_nonneg _ (fun _ => avg_nonneg _ (fun _ => norm_nonneg _))

theorem avg_square (g : Y → ℂ) :
    average μ (fun x => (↑‖average ν (fun y => g y * A x y)‖ : ℂ)^2) =
    average ν (fun y => average ν (fun z => g y * conj (g z) * gram μ A y z)) := by
  have he (x : X) :
      (↑‖average ν (fun y => g y * A x y)‖ : ℂ)^2 =
        average ν (fun y => average ν
          (fun z => g y * conj (g z) * (A x y * conj (A x z)))) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      average_conj, average_mul]
    congr 1
    funext y
    rw [mul_average]
    congr 1
    funext z
    rw [map_mul]
    ring
  simp_rw [he]
  rw [average_swap μ ν (fun x y => average ν (fun z =>
    g y * conj (g z) * (A x y * conj (A x z))))]
  congr 1
  funext y
  rw [average_swap μ ν (fun x z => g y * conj (g z) * (A x y * conj (A x z)))]
  simp_rw [gram, mul_average]

theorem two_block (f : X → ℂ) (g : Y → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) :
    ‖average μ (fun x => f x * average ν (fun y => g y * A x y))‖^2 ≤ energy μ ν A := by
  let b := fun x => average ν (fun y => g y * A x y)
  have he : (↑(∑ x, μ.mass x * ‖b x‖^2) : ℂ) =
      average ν (fun y => average ν (fun z => g y * conj (g z) * gram μ A y z)) := by
    rw [← avg_square μ ν A g]
    simp only [average, b, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine (bounded_mean μ f b hf).trans ?_
  apply le_trans (b := ‖(↑(∑ x, μ.mass x * ‖b x‖^2) : ℂ)‖)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  rw [he]
  refine (average_norm _ _).trans (avg_mono ν ?_)
  intro y
  refine (average_norm _ _).trans (avg_mono ν ?_)
  intro z
  simp only [norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hg y)).trans (hg z))

variable [Fintype I] [DecidableEq I]

theorem energy_product (ρ : I → Law X) (σ : I → Law Y) (B : I → X → Y → ℂ) :
    energy (jointLaw ρ) (jointLaw σ) (fun x y => ∏ i, B i (x i) (y i)) =
      ∏ i, energy (ρ i) (σ i) (B i) := by
  have h (y z : I → Y) :
      gram (jointLaw ρ) (fun x y => ∏ i, B i (x i) (y i)) y z =
      ∏ i, gram (ρ i) (B i) (y i) (z i) := by
    simp only [gram, map_prod, ← Finset.prod_mul_distrib]
    exact average_prod ρ (fun i x => B i x (y i) * conj (B i x (z i)))
  unfold energy
  simp_rw [h, norm_prod]
  have hi (y : I → Y) := avg_prod σ (fun i z => ‖gram (ρ i) (B i) (y i) z‖)
  simp_rw [hi]
  exact avg_prod σ (fun i y => avg (σ i) (fun z => ‖gram (ρ i) (B i) y z‖))

end OrderedPhases.Power
