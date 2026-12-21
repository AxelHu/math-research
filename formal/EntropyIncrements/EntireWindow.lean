import EntropyIncrements.Tent

/-!
# The simultaneous comparison on each full interval

The two sides of the interval control the two terms in the
two-noise comparison. The common term is bounded with coefficient
one. Only the signal term pays a factor exp (2h).
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

theorem tent_factors {h u : ℝ} :
    exp (2*min u (h-u)) * exp (-(2*u)) ≤ 1 ∧
    exp (2*min u (h-u)) ≤ exp (-(2*u)) * exp (2*h) := by
  rw [← exp_add,Real.exp_le_one_iff,← exp_add,Real.exp_le_exp]
  constructor
  · linarith only [min_le_left u (h-u)]
  · linarith only [min_le_right u (h-u)]

theorem separate_terms {l x m q a b c : ℝ} (hm : 0 < m) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l)
    (h₁ : l*q ≤ 1) (h₂ : l ≤ q*c)
    (hi : q*x^2*(1-m) ≤ m*(b+q^2*a)) :
    x^2 * (l * odds (1-m)) ≤ a + c*b := by
  rw [odds,sub_sub_cancel,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hm]
  apply le_of_mul_le_mul_left _ hq
  have hh := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hq.le (mul_nonneg hm.le ha))
  linarith only [mul_le_mul_of_nonneg_left hi hl,hh,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hm.le hb)]

namespace RealData

variable {J : Type*} [Fintype J] {w L : J → ℝ} {H : ℝ} (A : RealData w H L)

theorem all_shifts (j : J) {h : ℝ} (t u : ℝ) (hu : u ∈ Set.Icc 0 h) :
    (A.full.M t)^2 * tent h (A.part j).f t u ≤
      A.η t + exp (2*h)*A.Q j t := by
  have hq : exp (-(2*u)) ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨exp_pos _,Real.exp_le_one_iff.mpr (by linarith only [hu.1])⟩
  have ht := A.test t j _ hq
  rw [log_exp,show t- -(2*u)/2 = t+u by ring] at ht
  obtain ⟨h₁,h₂⟩ := tent_factors (h := h) (u := u)
  exact separate_terms ((A.part j).unit _).1 hq.1
    (A.eta_nonneg t) (A.Q_nonneg j t) (exp_pos _).le h₁ h₂ ht

theorem whole_window (j : J) {h : ℝ} (E : Envelope h (A.part j).f) (t : ℝ) :
    (A.full.M t)^2 * odds (E.g t) ≤ A.η t + exp (2*h)*A.Q j t := by
  obtain ⟨u,hu,he⟩ := E.attain t
  rw [he]
  exact A.all_shifts j t u hu

end RealData
end EntropyIncrements
