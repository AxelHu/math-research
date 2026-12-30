module
public import SquareRepair.Affinity

/-!
# Product comparison for failure counts

Upper bounds for all joint successes suffice. We make no independence
assumption on the law of these tests.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {Ω R : Type*} [Fintype Ω]

def misses (S : Finset R) (g : Ω → R → Prop) (x : Ω) : ℕ :=
  #{r ∈ S | ¬ g x r}

def hits (P : Ω → ℝ) (g : Ω → R → Prop) (S : Finset R) :=
  ∑ x, if ∀ r ∈ S, g x r then P x else 0

omit [Fintype Ω] in
lemma misses_pow (t : ℝ) (S : Finset R) (g : Ω → R → Prop) (x : Ω) :
    t ^ misses S g x =
      ∏ r ∈ S, (((if g x r then (1 : ℝ) else 0) * (1 - t)) + t) := by
  calc
    _ = ∏ r ∈ S, if g x r then (1 : ℝ) else t := by
      rw [prod_ite, prod_const, prod_const, one_pow, one_mul]
      rfl
    _ = _ := by
      refine prod_congr rfl fun r _ => ?_
      split <;> ring

lemma hits_prod (P : Ω → ℝ) (g : Ω → R → Prop) (S : Finset R) :
    (∑ x, P x * ∏ r ∈ S, if g x r then (1 : ℝ) else 0) = hits P g S := by
  simp only [prod_boole, mul_ite, mul_one, mul_zero, hits]

theorem generating_comparison (P : Ω → ℝ) (g : Ω → R → Prop)
    (S : Finset R) (s : R → ℝ)
    (h : ∀ T ⊆ S, hits P g T ≤ ∏ r ∈ T, (1 - s r))
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ x, P x * t ^ misses S g x) ≤ ∏ r ∈ S, ((1 - s r) * (1 - t) + t) := by
  classical
  simp only [misses_pow, prod_add, prod_mul_distrib, prod_const, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun T hT => ?_
  have hm := h T (mem_powerset.mp hT)
  rw [← hits_prod] at hm
  simp only [← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (pow_nonneg (sub_nonneg.mpr ht1) _)) (pow_nonneg ht _)

theorem generating_bound (P : Ω → ℝ) (g : Ω → R → Prop)
    (S : Finset R) (s : R → ℝ)
    (h : ∀ T ⊆ S, hits P g T ≤ ∏ r ∈ T, (1 - s r))
    (hs : ∀ r ∈ S, s r ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ x, P x * t ^ misses S g x) ≤ Real.exp ((t - 1) * ∑ r ∈ S, s r) := by
  refine (generating_comparison P g S s h t ht ht1).trans ?_
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun r hr => add_nonneg
    (mul_nonneg (sub_nonneg.mpr (hs r hr)) (sub_nonneg.mpr ht1)) ht) ?_
  intro r _
  exact le_trans (le_of_eq (by ring)) (Real.add_one_le_exp ((t - 1) * s r))

lemma misses_avg (P : Ω → ℝ) (g : Ω → R → Prop)
    (S : Finset R) (b : R → ℝ)
    (hp : ∑ x, P x = 1) (h : ∀ r ∈ S, (∑ x, if g x r then 0 else P x) ≤ b r) :
    (∑ x, P x * ((misses S g x : ℝ) + 1)) ≤ 1 + ∑ r ∈ S, b r := by
  have he (x : Ω) : (misses S g x : ℝ) =
      ∑ r ∈ S, if g x r then 0 else 1 := by
    simp [misses, ← sum_boole, ite_not]
  simp only [he, mul_add, mul_one, sum_add_distrib, hp, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, add_comm]
  exact add_le_add_right (sum_le_sum h) _

end
end PhasePrices.RankTransport
