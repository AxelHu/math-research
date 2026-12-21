import CutOverlaps.ShiftCharge

/-! The total bill at the root involves the ordinary
dispersion profiles of the original input laws. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Narrow

variable {Ω E K : Type*} [PseudoMetricSpace E] [Fintype K] {m : ℕ}
    (b : Dyadic.Chart E K)

theorem overlap_finite (p q : Law E) (T : Finset ℕ) :
    ∑ h ∈ T, Real.sqrt (b.ordinary p h * b.ordinary q h) ≤ overlap b.ordinary p q := by
  have low (h : ℤ) : Real.sqrt (b.ordinary p h * b.ordinary q h) ≤
      b.ordinary p h + b.ordinary q h := by
    simpa only [one_mul,div_one] using geometric zero_lt_one
      (Dyadic.nn_dispersion b.three p h) (Dyadic.nn_dispersion b.three q h)
  have sum := (Dyadic.summable b.three p).add (Dyadic.summable b.three q)
  have fine := Summable.of_nonneg_of_le (fun h => Real.sqrt_nonneg _) low sum
  have images := fine.sum_le_tsum (T.image (fun h : ℕ => (h:ℤ))) (fun _ _ => Real.sqrt_nonneg _)
  have inj : Set.InjOn (fun h : ℕ => (h:ℤ)) T := by
    intro x _ y _ e
    change (x:ℤ) = (y:ℤ) at e
    omega
  rw [sum_image inj] at images
  exact images

theorem root_cost (p : Fin m → Law E) (B : ℕ → Fin m → Bill Ω)
    (exactFee : ∀ h i, B h i Set.univ = b.ordinary (p i) h) (T : Finset ℕ) :
    ∑ h ∈ T, pairs (B h) Set.univ ≤ collisions b.ordinary p := by
  simp_rw [pairs_at]
  rw [sum_comm,collisions]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases h : i < j
  · simp only [half,if_pos h,exactFee]
    exact overlap_finite b _ _ T
  simp only [half,if_neg h,sum_const_zero,le_refl]

end CutOverlaps.Dictionary.Narrow
