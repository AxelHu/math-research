import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The good set can be chosen before fixing the observation or the
second measure. M n x can be the total mass of a neighbourhood of the
coarse cube of x. The same estimate applies to exceptional windows. -/

open MeasureTheory Filter Set
namespace SmoothDissonance.Removal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem union_cost (E : ℕ → Set X) (cost : ℕ → ℝ)
    (h : ∀ i, μ.real (E i) ≤ cost i) (hs : Summable cost) :
    μ.real (⋃ i, E i) ≤ ∑' i, cost i := by
  have hp (i : ℕ) : 0 ≤ cost i := measureReal_nonneg.trans (h i)
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hp)
  rw [ENNReal.ofReal_tsum_of_nonneg hp hs]
  apply (measure_iUnion_le E).trans
  exact ENNReal.tsum_le_tsum fun i =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ (E i)) (hp i)).mpr (h i)

/-- One scale. The threshold is an original mass, not a conditional one. -/
theorem one (M : X → ℝ) {u L : ℝ} (hu : 0 < u) (hL : 0 < L)
    (hM : ∀ x, 0 ≤ M x) (hi : Integrable (fun x => M x ^ u) μ) :
    μ.real {x | L ≤ M x} ≤ (∫ x, M x ^ u ∂μ) / L ^ u := by
  apply (le_div_iff₀' (Real.rpow_pos_of_pos hL u)).mpr
  have hsub : {x | L ≤ M x} ⊆ {x | L ^ u ≤ M x ^ u} :=
    fun _ hx => Real.rpow_le_rpow hL.le hx hu.le
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
    (Real.rpow_nonneg hL.le u)).trans
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x => Real.rpow_nonneg (hM x) u) hi _)

/-- Exponential decay of the neighbourhood moment yields a simultaneous
pointwise bound at every scale outside a set of small mass. -/
theorem all_scales (M : ℕ → X → ℝ) {u L C T R : ℝ}
    (hu : 0 < u) (hL : 0 < L) (hT : 0 < T) (hR : 0 ≤ R) (hgap : R < T ^ u)
    (hM : ∀ n x, 0 ≤ M n x) (hm : ∀ n, Measurable (M n))
    (hi : ∀ n, Integrable (fun x => M n x ^ u) μ)
    (hmom : ∀ n, (∫ x, M n x ^ u ∂μ) ≤ C * R ^ n) :
    ∃ G : Set X, MeasurableSet G ∧
      μ.real Gᶜ ≤ C / L ^ u * (1 - R / T ^ u)⁻¹ ∧
      ∀ x ∈ G, ∀ n : ℕ, M n x ≤ L * T ^ n := by
  let E := fun n : ℕ => {x | L * T ^ n ≤ M n x}
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_const (hm n)
  have ht := Real.rpow_pos_of_pos hT u
  have hr := div_nonneg hR ht.le
  have hlt := (div_lt_one ht).mpr hgap
  have hb (n : ℕ) : μ.real (E n) ≤ C / L ^ u * (R / T ^ u)^n := by
    have hl : 0 < L * T^n := by positivity
    calc
      _ ≤ (∫ x, M n x ^ u ∂μ) / (L * T^n)^u := one (M n) hu hl (hM n) (hi n)
      _ ≤ (C * R^n) / (L * T^n)^u :=
        div_le_div_of_nonneg_right (hmom n) (Real.rpow_nonneg hl.le _)
      _ = _ := by
        rw [Real.mul_rpow hL.le (pow_nonneg hT.le n),
          ← Real.rpow_natCast_mul hT.le, mul_comm (n:ℝ), Real.rpow_mul_natCast hT.le,
          div_pow, div_mul_div_comm]
  refine ⟨(⋃ n, E n)ᶜ, (MeasurableSet.iUnion hE).compl, ?_, ?_⟩
  · rw [compl_compl]
    have h := union_cost E _ hb ((summable_geometric_of_lt_one hr hlt).mul_left _)
    rwa [tsum_mul_left, tsum_geometric_of_lt_one hr hlt] at h
  · intro x hx n
    exact le_of_not_ge fun h => hx (mem_iUnion.mpr ⟨n, h⟩)

end SmoothDissonance.Removal
