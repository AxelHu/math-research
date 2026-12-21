import EntropyIncrements.EntireWindow

/-!
# Summing maximum tests with different interval lengths

The tangent inequality for odds makes the pointwise sum linear in
the signal and noise energies. The weights with zero mass can be kept.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ}

/-- Probability weights and admissible shifts. A zero probability
needs no positive test weight, and the last bound can be slack. -/
structure Allocation (w : J → ℝ) where
  θ : J → ℝ
  h : J → ℝ
  pos : ∀ j, 0 ≤ θ j
  length : ∀ j, 0 ≤ h j
  total : ∑ j, θ j = 1
  cap : ∀ j, θ j * exp (2*h j) ≤ w j

namespace RealData

variable (A : RealData w H L) (P : Allocation w)

/-- Each summand uses its own optimizing shift. -/
def maxTest (j : J) : Envelope (P.h j) (A.part j).f :=
  (A.part j).envelope (P.length j)

def contribution (j : J) : C(ℝ,ℝ) := P.θ j • (A.maxTest P j).g

theorem contribution_eq (j : J) (t : ℝ) :
    A.contribution P j t = P.θ j * (A.maxTest P j).g t := rfl

theorem contribution_nonneg (j : J) (t : ℝ) : 0 ≤ A.contribution P j t :=
  mul_nonneg (P.pos j) ((A.maxTest P j).unit t).1

theorem individual (j : J) (t : ℝ) :
    A.contribution P j t ≤ P.θ j * (A.η t + (1-A.full.M t)^2) + w j * A.Q j t := by
  have he := odds_tangent ((A.maxTest P j).unit t).2 (A.full.M t)
  have hw := A.whole_window j (A.maxTest P j) t
  rw [contribution_eq]
  linarith only [mul_le_mul_of_nonneg_left he (P.pos j),
    mul_le_mul_of_nonneg_left hw (P.pos j),
    mul_le_mul_of_nonneg_right (P.cap j) (A.Q_nonneg j t)]

theorem simultaneous (t : ℝ) :
    (∑ j, A.contribution P j t) ≤ A.full.f t := by
  have h := sum_le_sum (s := univ) (fun j _ => A.individual P j t)
  rw [sum_add_distrib,← sum_mul,P.total,one_mul] at h
  unfold Profile.f
  linarith only [h,A.budget t]

theorem each_le (j : J) (t : ℝ) : A.contribution P j t ≤ A.full.f t :=
  (single_le_sum (f := fun i => A.contribution P i t)
    (fun i _ => A.contribution_nonneg P i t) (mem_univ j)).trans (A.simultaneous P t)

end RealData
end EntropyIncrements
