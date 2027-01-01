import PNThin
import PNProbability

/-! # The digit product averaged against a finite slope distribution -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace Noise

variable {b : ℕ} (D : Noise b)

theorem test_le (n : ℕ) (x : ℝ) : D.test n x ≤ 1 :=
  (D.test_mono x (Nat.zero_le n)).trans (D.test_zero x).le

theorem first_moment (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hi : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x, D.test n x ∂μ) ≤
      μ.real Set.univ * h + μ.real {x | x ∈ Set.Icc (0:ℝ) 1 ∧ h ≤ D.test n x} := by
  let A := {x | x ∈ Set.Icc (0:ℝ) 1 ∧ h ≤ D.test n x}
  have meas : MeasurableSet A :=
    (isClosed_Icc.inter (isClosed_le continuous_const (D.test_continuous n))).measurableSet
  have testable : Integrable (D.test n) μ := by
    refine (integrable_const (1:ℝ)).mono' (D.test_continuous n).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => ?_))
    rw [Real.norm_eq_abs,abs_of_nonneg (D.test_nonneg _ _)]
    exact D.test_le n x
  have ind : Integrable (A.indicator (1 : ℝ → ℝ)) μ := (integrable_const (1:ℝ)).indicator meas
  have hi' : Integrable (fun x => h + A.indicator (1 : ℝ → ℝ) x) μ :=
    (integrable_const h).add ind
  refine (integral_mono_ae testable hi' ?_).trans ?_
  · refine hi.mono (fun x hx => ?_)
    change D.test n x ≤ h + A.indicator (1 : ℝ → ℝ) x
    by_cases high : h ≤ D.test n x
    · rw [Set.indicator_of_mem (show x ∈ A from ⟨hx,high⟩)]
      exact (D.test_le n x).trans (le_add_of_nonneg_left hh)
    · have ha : x ∉ A := fun ha => high ha.2
      rw [Set.indicator_of_notMem ha,add_zero]
      exact (not_le.mp high).le
  · rw [integral_add (integrable_const h) ind,integral_const,smul_eq_mul,
      integral_indicator_one meas]

theorem slope_average (hb : 1 < b) {r : ℝ} (hr : 1 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ∀ (n : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ],
      (∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) →
      ∀ L : ℝ, 0 ≤ L →
      (∀ z : ℤ, μ.real {x | |(b:ℝ)^n*x-z| ≤ 1/2} ≤ L) →
      (∫ x, D.test (n+1) x ∂μ) ≤ μ.real Set.univ * t^n + 2*r^n*L := by
  obtain ⟨t,ht,ht',cover⟩ := D.exponential_cover hb hr
  refine ⟨t,ht,ht',?_⟩
  intro n μ _ hi L hL box
  let A (z : ℤ) := {x : ℝ | |(b:ℝ)^n*x-z| ≤ 1/2}
  obtain ⟨s,card,sc⟩ := cover n
  refine (D.first_moment μ hi (n+1) (pow_pos ht n).le).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ ((measureReal_biUnion_finset_le (μ := μ) s A).trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    obtain ⟨z,hz,hx'⟩ := sc x hx.1.1 hx.1.2 hx.2
    exact Set.mem_iUnion₂.mpr ⟨z,hz,hx'⟩
  · refine (sum_le_sum (fun z _ => box z)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card hL

end Noise

end Normality
