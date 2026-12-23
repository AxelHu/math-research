import CutOverlaps.HistoryPosteriorPrice

/-! Hamming costs equal the sum of the actual disagreement
probabilities under conditional resampling. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

variable [Fintype I]

def disagreement (p : X → ℝ) (q : G → ℝ) (c : X → C) (z : G → X → Z)
    (v : X → I → A) (i : I) :=
  mean p q (withCoarse c z) (fun _ x y => if v x i ≠ v y i then 1 else 0)

theorem sum_mean (p : X → ℝ) (q : G → ℝ) (z : G → X → Z)
    (f : I → G → X → X → ℝ) :
    mean p q z (fun g x y => ∑ i, f i g x y) = ∑ i, mean p q z (f i) := by
  unfold mean
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]

theorem mean_distance (p : X → ℝ) (q : G → ℝ) (c : X → C) (z : G → X → Z)
    (v : X → I → A) :
    mean p q (withCoarse c z) (fun _ x y => (hamming (v x) (v y):ℝ)) =
      ∑ i, disagreement p q c z v i := by
  have eq (x y : X) : (hamming (v x) (v y):ℝ) =
      ∑ i, if v x i ≠ v y i then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp only [eq,disagreement]
  exact sum_mean _ _ _ (fun i _ x y => if v x i ≠ v y i then 1 else 0)

variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

include hp hq one unit

theorem hamming_bound {v : X → I → A} {L : ℝ}
    (bound : ∀ x y, c y = c x →
      collision q z x y ≤ tolerance (L*hamming (v x) (v y))) :
    L * ∑ i, disagreement p q c z v i ≤ information p q (withCoarse c z) ∧
      information p q (withCoarse c z) ≤ reported p q c z := by
  have h := posterior hp hq one unit (c := c) (z := z)
    (d := fun x y => L*hamming (v x) (v y)) bound
  rw [mean_mul,mean_distance] at h
  exact h

end CutOverlaps.History.Posterior
