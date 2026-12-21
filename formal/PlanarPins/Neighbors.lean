import PlanarPins.Curvature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A large value in a unit interval forces mass in its enlargement, whose overlap is uniformly bounded. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

def triple (i : ℤ) : Set ℝ := Set.Ioc (i-1:ℝ) (i+2)

theorem pay_interval {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f volume)
    (hp : ∀ x, 0 ≤ f x) {i : ℤ} {x δ B : ℝ}
    (hx : x ∈ Set.Icc (i:ℝ) (i+1)) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : ∀ z, |z| ≤ δ → B ≤ f (x+z)+f (x-z)) :
    δ*B ≤ ∫ r in triple i, f r := by
  have ha : Continuous (fun z => f (x+z)) := hc.comp (continuous_const.add continuous_id)
  have hb : Continuous (fun z => f (x-z)) := hc.comp (continuous_const.sub continuous_id)
  have h₁ := ha.intervalIntegrable (μ:=volume) 0 δ
  have h₂ := hb.intervalIntegrable (μ:=volume) 0 δ
  have hm := intervalIntegral.integral_mono_on hd
    ((continuous_const (y:=B)).intervalIntegrable _ _) (h₁.add h₂)
    (fun z hz => h z (by rw [abs_of_nonneg hz.1];exact hz.2))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left,add_zero,sub_zero,add_comm] at hm
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le (by linarith only [hd])] at hm
  apply hm.trans
  refine setIntegral_mono_set hi.integrableOn (Filter.Eventually.of_forall hp)
    (Filter.Eventually.of_forall ?_)
  intro r hr
  exact ⟨by linarith only [hx.1,hd',hr.1],by linarith only [hx.2,hd',hr.2]⟩

theorem count_overlap (s : Finset ℤ) (r : ℝ) :
    (s.filter fun i => r ∈ triple i).card ≤ 4 := by
  have h : (s.filter fun i => r ∈ triple i) ⊆ Finset.Icc (⌊r⌋-2) (⌊r⌋+1) := by
    intro i hi
    have hr := (mem_filter.mp hi).2
    have hlo := Int.floor_le r
    have hhi := Int.lt_floor_add_one r
    apply Finset.mem_Icc.mpr
    constructor
    · have hh : (⌊r⌋:ℝ)-2 ≤ i := by linarith only [hr.2,hlo]
      exact_mod_cast hh
    · have hh : (i:ℝ) < ⌊r⌋+2 := by linarith only [hr.1,hhi]
      have hh' : i < ⌊r⌋+2 := by exact_mod_cast hh
      omega
  apply (card_le_card h).trans
  rw [Int.card_Icc]
  omega

theorem overlap {f : ℝ → ℝ} (hi : Integrable f volume) (hp : ∀ r, 0 ≤ f r)
    (s : Finset ℤ) : (∑ i ∈ s, ∫ r in triple i, f r) ≤ 4*∫ r, f r := by
  have hh (i : ℤ) : MeasurableSet (triple i) := measurableSet_Ioc
  have ha (i : ℤ) (_ : i ∈ s) := hi.indicator (hh i)
  have h (r : ℝ) : (∑ i ∈ s, (triple i).indicator f r) ≤ 4*f r := by
    simp only [Set.indicator_apply,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_overlap s r) (hp r)
  have he := integral_mono (integrable_finset_sum s ha) (hi.const_mul 4) h
  rw [integral_finset_sum s ha,integral_const_mul] at he
  simp_rw [integral_indicator (hh _)] at he
  exact he

end Trace

end PlanarPins
