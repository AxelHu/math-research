import WeightedSpectrum.FourStrong

/-! The dual weight for a capped score at order 1/17. A strict
upper bound on its partition sum is a strict upper bound on the score. -/

noncomputable section
namespace WeightedSpectrum.Four.Dual
open Finset
open Affine (shannon duration divergence score)

def weight (p : Label → ℝ) (s x : ℝ) (g : Label) :=
  Real.exp (((1-x-s) * (-Real.log g.1) + (1/16)*Real.log (p g)) / (x+1/16))

def partition (T : Finset Label) (p : Label → ℝ) (s x : ℝ) :=
  ∑ g ∈ T, weight p s x g

def balance (T : Finset Label) (p u : Label → ℝ) (s x : ℝ) :=
  (1-x-s)*duration T u + x*shannon T u - (1/16)*divergence T u p

def supports (x H D : ℝ) : Prop :=
  (x = 0 ∧ D ≤ H) ∨ (x = 1 ∧ H ≤ D) ∨ H = D

variable {T : Finset Label} {p u : Label → ℝ} {s x : ℝ}

theorem weight_pos (p : Label → ℝ) (s x : ℝ) (g : Label) :
    0 < weight p s x g := Real.exp_pos _

theorem partition_pos (ht : T.Nonempty) (p : Label → ℝ) (s x : ℝ) :
    0 < partition T p s x := sum_pos (fun g _ => weight_pos _ _ _ g) ht

theorem scaled_score (p : Label → ℝ) (s : ℝ) (hd : 0 < duration T u) :
    duration T u * (score T u p-s) =
      min (duration T u) (shannon T u) - (1/16)*divergence T u p - s*duration T u := by
  rw [score, mul_sub, mul_sub, mul_min_of_nonneg _ _ hd.le, mul_one,
    mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', mul_comm _ s]

theorem score_le_balance (p : Label → ℝ) (s : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < duration T u) :
    duration T u * (score T u p-s) ≤ balance T p u s x := by
  rw [scaled_score _ _ hd, balance]
  have hl := mul_le_mul_of_nonneg_left (min_le_left (duration T u) (shannon T u))
    (sub_nonneg.mpr hx.2)
  have hr := mul_le_mul_of_nonneg_left (min_le_right (duration T u) (shannon T u)) hx.1
  linarith only [hl,hr]

theorem score_eq_balance (p : Label → ℝ) (s : ℝ) (hd : 0 < duration T u)
    (hx : supports x (shannon T u) (duration T u)) :
    duration T u * (score T u p-s) = balance T p u s x := by
  rw [scaled_score _ _ hd, balance]
  rcases hx with ⟨rfl,h⟩|⟨rfl,h⟩|h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring
  · rw [h,min_self]
    ring

theorem expansion (T : Finset Label) (p u : Label → ℝ) (s : ℝ) (hx : 0 ≤ x) :
    balance T p u s x =
      (x+1/16) * ∑ g ∈ T, u g * (Real.log (weight p s x g) - Real.log (u g)) := by
  unfold balance duration shannon divergence
  simp only [mul_neg, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [weight, Real.log_exp]
  have hp : 0 < x + 1/16 := by linarith
  field_simp
  ring

theorem balance_le (p : Label → ℝ) (s : ℝ) (hx : 0 ≤ x)
    (h0 : ∀ g ∈ T, 0 ≤ u g) (ht : ∑ g ∈ T, u g = 1) :
    balance T p u s x ≤ (x+1/16) * (partition T p s x - 1) := by
  rw [expansion T p u s hx]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← ht,partition, ← sum_sub_distrib]
  refine sum_le_sum fun g hg => ?_
  have hw := weight_pos p s x g
  rcases (h0 g hg).eq_or_lt with h|h
  · rw [← h, zero_mul, sub_zero]
    exact hw.le
  · have hh := Real.log_le_sub_one_of_pos (div_pos hw h)
    rw [Real.log_div hw.ne' h.ne'] at hh
    have hb := mul_le_mul_of_nonneg_left hh h.le
    rwa [mul_sub (u g) (_ / _), mul_div_cancel₀ _ h.ne', mul_one] at hb

end WeightedSpectrum.Four.Dual
