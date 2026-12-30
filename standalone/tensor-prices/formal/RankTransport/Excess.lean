module
public import RankTransport.Generating
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrated comparison at the critical slope
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


open MeasureTheory PhasePrices.SquareRepair
variable {Ω R : Type*} [Fintype Ω]

lemma integrated_powers (P : Ω → ℝ) (N : Ω → ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, ∑ x, P x * t ^ N x) =
      ∑ x, P x * ((N x : ℝ) + 1)⁻¹ := by
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  intro x _
  exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _

lemma integrated_exp (S : ℝ) :
    S * (∫ t : ℝ in (0:ℝ)..1, Real.exp ((t - 1) * S)) = 1 - Real.exp (-S) := by
  rw [intervalIntegral.integral_comp_sub_right (fun t => Real.exp (t * S)) 1,
    intervalIntegral.mul_integral_comp_mul_right (f := Real.exp), integral_exp]
  simp

theorem inverse_moment (P : Ω → ℝ) (g : Ω → R → Prop)
    (S : Finset R) (s : R → ℝ)
    (h : ∀ T ⊆ S, hits P g T ≤ ∏ r ∈ T, (1 - s r))
    (hs : ∀ r ∈ S, 0 ≤ s r) (hs1 : ∀ r ∈ S, s r ≤ 1) :
    (∑ r ∈ S, s r) * (∑ x, P x * ((misses S g x : ℝ) + 1)⁻¹) ≤
      1 - Real.exp (-(∑ r ∈ S, s r)) := by
  rw [← integrated_powers, ← integrated_exp]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hs)
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
  · exact (continuous_finsetSum _ (fun x _ =>
      continuous_const.mul (continuous_id.pow (misses S g x)))).intervalIntegrable _ _
  · exact ((continuous_id.sub continuous_const).mul continuous_const).rexp.intervalIntegrable _ _
  exact fun t ht => generating_bound P g S s h hs1 t ht.1 ht.2

/-- Every chosen set of tests has total excess at most one, with no
independence requirement on the target law. -/
theorem excess (μ ν : Ω → ℝ) (g : Ω → R → Prop)
    (S : Finset R) (s b : R → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (hν : ∀ x, 0 ≤ ν x)
    (hm : ∀ r ∈ S, (∑ x, if g x r then 0 else μ x) ≤ b r)
    (h : ∀ T ⊆ S, hits ν g T ≤ ∏ r ∈ T, (1 - s r))
    (hs : ∀ r ∈ S, 0 ≤ s r) (hs1 : ∀ r ∈ S, s r ≤ 1) :
    (affinity μ ν) ^ 2 * (∑ r ∈ S, s r) - ∑ r ∈ S, b r ≤ 1 := by
  let W (x : Ω) := (misses S g x : ℝ) + 1
  have hw (x : Ω) : 0 < W x := by unfold W; positivity
  have hcs := weighted_cs μ ν (fun x => (W x)⁻¹) hμ hν (fun x => inv_pos.mpr (hw x))
  simp only [inv_inv] at hcs
  have hpos : 0 ≤ ∑ x, μ x * W x := sum_nonneg fun x _ => mul_nonneg (hμ x) (hw x).le
  have hM := (inverse_moment ν g S s h hs hs1).trans
    (sub_le_self _ (Real.exp_pos _).le)
  have h1 := mul_le_mul_of_nonneg_right hcs (sum_nonneg hs)
  rw [mul_assoc, mul_comm (∑ x, ν x * (W x)⁻¹)] at h1
  rw [sub_le_iff_le_add]
  exact h1.trans ((mul_le_mul_of_nonneg_left hM hpos).trans
    (by rw [mul_one]; exact misses_avg μ g S b hμ1 hm))

end
end PhasePrices.RankTransport
