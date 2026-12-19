import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite Shannon entropy and relative entropy with possible zero weights.
Divergence inequalities explicitly require domination on the positive support. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

variable {I : Type*} [Fintype I]

structure IsLaw (a : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  total : ∑ i, a i = 1

def Shannon (a : I → ℝ) : ℝ := -∑ i, a i * log (a i)

def KL (a p : I → ℝ) : ℝ := ∑ i, a i * log (a i / p i)

theorem IsLaw.exists_pos {a : I → ℝ} (ha : IsLaw a) : ∃ i, 0 < a i := by
  by_contra! h
  have hsum : ∑ i, a i ≤ 0 := sum_nonpos fun i _ => h i
  rw [ha.total] at hsum
  exact one_pos.not_ge hsum

theorem IsLaw.le_one {a : I → ℝ} (ha : IsLaw a) (i : I) : a i ≤ 1 :=
  (single_le_sum (fun j _ => ha.nonneg j) (mem_univ i)).trans_eq ha.total

theorem KL_self (a : I → ℝ) : KL a a = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : a i = 0
  · rw [hi, zero_mul]
  · rw [div_self hi, log_one, mul_zero]

theorem mass_log_div {x y : ℝ} (hy : 0 < y) :
    x * log (x / y) = x * log x - x * log y := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [log_div hx hy.ne', mul_sub]

theorem KL_expand (a : I → ℝ) {p : I → ℝ} (hp : ∀ i, 0 < p i) :
    KL a p = -Shannon a - ∑ i, a i * log (p i) := by
  unfold KL Shannon
  rw [neg_neg, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => mass_log_div (hp i)

theorem mass_log_div_strict {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) (hxy : x ≠ y) :
    x - y < x * log (x / y) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    have hp := lt_of_le_of_ne hy hxy
    simpa using neg_neg_of_pos hp
  have hp := hs h
  have hne : y / x ≠ 1 := fun he => hxy ((div_eq_one_iff_eq h.ne').mp he).symm
  have hlt := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hp h) hne) h
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one, log_div hp.ne' h.ne'] at hlt
  rw [log_div h.ne' hp.ne']
  linarith

theorem mass_log_div_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : x - y ≤ x * log (x / y) := by
  by_cases he : x = y
  · subst y
    by_cases hz : x = 0
    · simp [hz]
    · simp [div_self hz]
  exact (mass_log_div_strict hx hy hs he).le

theorem KL_mass_bound {a p : I → ℝ} (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ i, 0 < a i → 0 < p i) :
    (∑ i, a i) - ∑ i, p i ≤ KL a p := by
  rw [← sum_sub_distrib]
  exact sum_le_sum fun i _ => mass_log_div_lower (ha i) (hp i) (hs i)

theorem KL_nonneg {a p : I → ℝ} (ha : IsLaw a) (hp : IsLaw p)
    (hs : ∀ i, 0 < a i → 0 < p i) : 0 ≤ KL a p := by
  simpa [ha.total, hp.total] using KL_mass_bound ha.nonneg hp.nonneg hs

theorem KL_eq_zero_iff {a p : I → ℝ} (ha : IsLaw a) (hp : IsLaw p)
    (hs : ∀ i, 0 < a i → 0 < p i) : KL a p = 0 ↔ a = p := by
  refine ⟨fun he => ?_, fun he => he ▸ KL_self a⟩
  funext i
  by_contra hi
  have hlt : ∑ j, (a j - p j) < KL a p :=
    sum_lt_sum (fun j _ => mass_log_div_lower (ha.nonneg j) (hp.nonneg j) (hs j))
      ⟨i, mem_univ i, mass_log_div_strict (ha.nonneg i) (hp.nonneg i) (hs i) hi⟩
  rw [sum_sub_distrib, ha.total, hp.total, sub_self, he] at hlt
  exact lt_irrefl _ hlt

end AnalyticSpectrum
