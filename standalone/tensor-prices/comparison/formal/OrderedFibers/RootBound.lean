module

public import OrderedFibers.Signs

@[expose] public section

/-!
# The square root of the number of observable tuples suffices

Orthogonal sign tests bound the sum of squared amplitudes by the
square of the one-input optimum. Cauchy--Schwarz on the actual
image gives the ratio used in the logarithmic estimate.
-/

noncomputable section
namespace OrderedPhases.Power.Fibers

variable {J D X : Type} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype X] (L : J → X → D) (μ : Law X) (q : X → Circle)

theorem test_transform (σ : Probe J D) :
    ‖transform (amplitude L μ q) σ‖ ≤ value L μ q := by
  let f : J → D → Ball := fun j d => ⟨sign (σ j d), (sign_norm _).le⟩
  have he : transform (amplitude L μ q) σ = payoff L μ q f := by
    simp only [transform, amplitude, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    simp only [part, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  rw [he]
  exact test_le _ _ _ _

theorem squares : ∑ d, ‖amplitude L μ q d‖^2 ≤ value L μ q ^ 2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun σ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (test_transform L μ q σ) 2)
  rw [parseval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  exact le_of_mul_le_mul_left he (by positivity)

def count (L : J → X → D) : ℕ := (Finset.univ.image (key L)).card

theorem count_bound : mass L μ q ≤ Real.sqrt (count L) * value L μ q := by
  let A := Finset.univ.image (key L)
  have he : ∑ d ∈ A, ‖amplitude L μ q d‖ = mass L μ q := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro d _ hd
    have hn (x : X) : key L x ≠ d :=
      fun hx => hd (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    simp [amplitude, part, hn]
  have hsq : ∑ d ∈ A, ‖amplitude L μ q d‖^2 ≤ value L μ q ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun _ _ _ => sq_nonneg _)).trans (squares L μ q)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (value_nonneg _ _ _))
  rw [← he, mul_pow, Real.sq_sqrt (by positivity)]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ))
    (fun d => ‖amplitude L μ q d‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

end OrderedPhases.Power.Fibers
