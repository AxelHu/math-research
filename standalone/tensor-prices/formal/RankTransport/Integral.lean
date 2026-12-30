module
public import RankTransport.Profile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integral of the rank function as a sum of interval lengths
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


open MeasureTheory

variable {K R C : Type*} [Field K] [Fintype R] [Fintype C]

lemma strength_bound (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (r : R)
    (hs : ∀ c, s c ≤ 1/2) : strength A b s r ≤ 1/2 := by
  apply (max'_le_iff _ _).mpr
  intro t ht
  rcases mem_insert.mp ht with h|h
  · rw [h]; norm_num
  obtain ⟨c,_,rfl⟩ := mem_image.mp h
  exact hs c

lemma integrate_intervals (b a : R → ℝ) :
    (∫ p : ℝ, (↑(#{r | b r ≤ p ∧ p ≤ a r}) : ℝ)) =
      ∑ r, max (a r - b r) 0 := by
  let F := fun (r : R) => (Set.Icc (b r) (a r)).indicator (fun _ => (1 : ℝ))
  have he (p : ℝ) : (↑(#{r | b r ≤ p ∧ p ≤ a r}) : ℝ) = ∑ r, F r p := by
    simp [F, Set.indicator, sum_boole]
  have hF (r : R) : Integrable (F r) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  simp_rw [he]
  rw [integral_finsetSum _ (fun r _ => hF r)]
  refine sum_congr rfl fun r _ => ?_
  unfold F
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul, mul_one]

/-- Integrating on positive p avoids any convention for zero-mass pairs.
The upper endpoint can be left at infinity if all masses are at most 1/2. -/
theorem integrate_profile (A : Matrix R C K) (b : R → ℝ) (s : C → ℝ) (q : ℝ)
    (hq : 0 < q) (hb : ∀ r, 0 ≤ b r) (hs : ∀ c, s c ≤ 1/2) :
    (∫ p : ℝ in Set.Ioc 0 (q / 2), (rankAt A b s p (p/q) : ℝ)) =
      ∑ r, max (q * strength A b s r - b r) 0 := by
  let f (p : ℝ) : ℝ := ↑(#{r | b r ≤ p ∧ p ≤ q * strength A b s r})
  rw [← integrate_intervals]
  have he : (∫ p : ℝ in Set.Ioc 0 (q / 2), (rankAt A b s p (p/q) : ℝ)) =
      ∫ p : ℝ in Set.Ioc 0 (q / 2), f p := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro p hp
    change (rankAt A b s p (p/q) : ℝ) = f p
    rw [rank_profile A b s p (p/q) (div_pos hp.1 hq)]
    simp only [f, div_le_iff₀ hq, mul_comm _ q]
  rw [he, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
  have heq : (Set.Icc 0 (q / 2)).indicator f = f := by
    funext p
    by_cases hp : p ∈ Set.Icc 0 (q / 2)
    · exact Set.indicator_of_mem hp f
    rw [Set.indicator_of_notMem hp]
    have hn (r : R) : ¬ (b r ≤ p ∧ p ≤ q * strength A b s r) := by
      rintro ⟨h1,h2⟩
      apply hp
      refine ⟨(hb r).trans h1, h2.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left (strength_bound A b s r hs) hq.le).trans_eq (by ring)
    simp [f, hn]
  rw [heq]

end
end PhasePrices.RankTransport
