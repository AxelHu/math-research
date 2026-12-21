import PlanarPins.Incidence

/-! A measurable majorant works for every exceptional interval list at every pin. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace AngularField

variable {X I F : Type*} [Fintype X] [Fintype I] [MeasurableSpace F]
  {ν : Measure F} {H : ℝ} (T : AngularField X I ν H) (μ : Cloud X)

/-- No measurability assumption on the finite list is necessary. -/
theorem list_bound (p : F) (s : Finset I) {D τ : ℝ} (hD : s.card ≤ D) (hτ : 0 < τ) :
    (∑ i ∈ s, T.score μ p i) ≤ D*τ+T.square μ p/τ := by
  have h (i : I) (_ : i ∈ s) : T.score μ p i ≤ τ+(T.score μ p i)^2/τ := by
    rw [←sub_le_iff_le_add',le_div_iff₀ hτ]
    linarith only [sq_nonneg (T.score μ p i-τ),sq_nonneg (T.score μ p i),sq_nonneg τ]
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right hD hτ.le)
    (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) hτ.le))

/-- Good frequencies cost α, every other frequency costs at most one. -/
theorem mix_bound (p : F) {D τ α : ℝ} (hτ : 0 < τ) (hα : 0 ≤ α)
    (w : I → ℝ) (s : Finset I) (hD : s.card ≤ D)
    (hall : ∀ i, w i ≤ 1) (hgood : ∀ i ∉ s, w i ≤ α) :
    (∑ i, w i*T.score μ p i) ≤ α*H+(D*τ+T.square μ p/τ) := by
  have he (i : I) (_ : i ∈ univ) :
      w i*T.score μ p i ≤ α*T.score μ p i+(if i ∈ s then T.score μ p i else 0) := by
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      exact (mul_le_of_le_one_left (T.positive μ p i) (hall i)).trans
        (le_add_of_nonneg_left (mul_nonneg hα (T.positive μ p i)))
    · rw [if_neg hi,add_zero]
      exact mul_le_mul_of_nonneg_right (hgood i hi) (T.positive μ p i)
  have hh := sum_le_sum he
  rw [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (T.line μ p) hα)
    (T.list_bound μ p s hD hτ))

theorem integral_bound [IsProbabilityMeasure ν] {D τ α V : ℝ}
    (hτ : 0 < τ) (hα : 0 ≤ α)
    (hv : (∫ p, T.square μ p ∂ν) ≤ V)
    (Z : F → ℝ) (hz : Integrable Z ν)
    (h : ∀ p, ∃ (w : I → ℝ) (s : Finset I),
      Z p ≤ ∑ i, w i*T.score μ p i ∧
        s.card ≤ D ∧ (∀ i, w i ≤ 1) ∧ (∀ i ∉ s, w i ≤ α)) :
    (∫ p, Z p ∂ν) ≤ α*H+(D*τ+V/τ) := by
  have ha := integrable_const (μ:=ν) (α*H+D*τ)
  have hb : Integrable (fun p => T.square μ p/τ) ν := (T.square_integrable μ).div_const _
  have hm (p : F) : Z p ≤ (α*H+D*τ)+T.square μ p/τ := by
    obtain ⟨w,s,hz',hD,ha',hg⟩ := h p
    rw [add_assoc]
    exact hz'.trans (T.mix_bound μ p hτ hα w s hD ha' hg)
  have h' := integral_mono hz (ha.add hb) hm
  simp only [Pi.add_apply] at h'
  rw [integral_add ha hb,integral_const,integral_div,probReal_univ,one_smul,add_assoc] at h'
  exact h'.trans (add_le_add le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right hv hτ.le)))

end AngularField

end PlanarPins
