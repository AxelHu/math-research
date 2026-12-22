import EntropySubgroups.Profile.Upper
import EntropySubgroups.Profile.Lower

/-!
# The gap in the minimum sum entropy

This comparison is for the constrained minimum, with both constraints
as lower bounds. The construction proving strictness need not minimise.
-/

noncomputable section
open Real
namespace EntropySubgroups.Profile

def gap (G : Type*) [AddCommGroup G] [Fintype G] (u v : ℝ) :=
  bench u v - minimum G u v

def rate (R : ℝ) := exp (3 - log (1 + max 0 ((R-1)/2)) / 3202) / 2

variable {u v : ℝ}

private theorem bench_order (hv : v ≤ u) :
    bench u v ≤ u + exp (-(2*|u-v|))/2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hv)]
  have he : exp (2*u) + exp (2*v) = exp (2*u) * (1+exp (-(2*(u-v)))) := by
    rw [mul_add, mul_one, ← exp_add, show 2*u+ -(2*(u-v)) = 2*v by ring]
  rw [bench, he, log_mul (exp_pos _).ne' (by positivity), log_exp]
  linarith only [log_le_sub_one_of_pos (show 0 < 1+exp (-(2*(u-v))) by positivity)]

theorem bench_upper (u v : ℝ) :
    bench u v ≤ max u v + exp (-(2*|u-v|))/2 := by
  rcases le_total v u with h | h
  · rw [max_eq_left h]
    exact bench_order h
  · rw [bench_comm, max_eq_right h, abs_sub_comm]
    exact bench_order h

theorem gap_upper (G : Type*) [AddCommGroup G] [Fintype G]
    (hu : u ≤ log (Nat.card G)) (hv : v ≤ log (Nat.card G)) :
    gap G u v ≤ min (exp (-(2*|u-v|))/2) (rate (sep G (max u v))) := by
  unfold gap
  refine le_min ?_ ?_
  · linarith only [bench_upper u v, max_le_minimum G hu hv]
  obtain ⟨X,Y,hX,hY,h₁,h₂,h₃⟩ := minimum_attained G hu hv
  rw [← h₃]
  exact lower_half hX hY h₁ h₂ (fun V => sep_le V (max u v))

theorem gap_lower :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (G : Type*) [AddCommGroup G] [Fintype G]
      (u v : ℝ), 0 ≤ u → 0 ≤ v → u ≤ log (Nat.card G) → v ≤ log (Nat.card G) →
      discount c C u v (sep G (max u v)) ≤ gap G u v := by
  obtain ⟨c,C,hc,hC,h⟩ := upper
  refine ⟨c,C,hc,hC,?_⟩
  intro G _ _ u v hu hv ht hw
  exact le_sub_iff_add_le'.mpr (h G u v hu hv ht hw)

theorem gap_pos (G : Type*) [AddCommGroup G] [Fintype G] (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : u ≤ log (Nat.card G)) (hw : v ≤ log (Nat.card G)) : 0 < gap G u v := by
  obtain ⟨c,C,hc,_,h⟩ := gap_lower
  exact (discount_pos hc).trans_le (h G u v hu hv ht hw)

end EntropySubgroups.Profile
