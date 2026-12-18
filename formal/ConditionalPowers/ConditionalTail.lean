import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

/-! Large conditional-cylinder densities are eventually excluded. This is
the weighted small-cell and Borel–Cantelli step in Section 5, after the
refinement and Fourier estimates give a summable aggregate L1 tail. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ConditionalPowers.ConditionalTail

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem density_tail (ν : Measure Y) {g f : Y → ℝ} (hg : Measurable g)
    (p : ℝ≥0) {B T : ℝ} (hT : 2*B≤T) (h : ∀ y, f y≤B) :
    (ν.withDensity (fun y => (p:ℝ≥0∞)*ENNReal.ofReal (g y))) {y | T<g y} ≤
      2*(p:ℝ≥0∞)*(∫⁻ y, ‖g y-f y‖ₑ ∂ν) := by
  let E := {y | T<g y}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hg
  rw [withDensity_apply _ hE]
  have point (y : Y) (hy : y∈E) : ENNReal.ofReal (g y) ≤ 2*‖g y-f y‖ₑ := by
    have hr : g y ≤ 2*‖g y-f y‖ := by
      have hg' : T<g y := hy
      linarith [Real.le_norm_self (g y-f y),h y]
    have he := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (by norm_num),ofReal_norm_eq_enorm] at he
    simpa using he
  calc
    _ ≤ ∫⁻ y in E, 2*(p:ℝ≥0∞)*‖g y-f y‖ₑ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hE] with y hy
      calc
        _ ≤ (p:ℝ≥0∞)*(2*‖g y-f y‖ₑ) := mul_le_mul_right (point y hy) _
        _ = _ := by ac_rfl
    _ ≤ ∫⁻ y, 2*(p:ℝ≥0∞)*‖g y-f y‖ₑ ∂ν := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)

/-- The full address law eventually sees bounded conditional densities on
the prefix containing the address. Prefix spaces may vary with scale.
The hypothesis is summability of the weighted L1 approximation error,
not pointwise membership in a good set or independence of the events. -/
theorem ae_eventually_cylinder_density (μ : Measure X) (ν : Measure Y)
    (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (F : X → Y) (hF : Measurable F)
    (cell : ∀ n, X → ι n)
    (g f : ∀ n, ι n → Y → ℝ) (hg : ∀ n i, Measurable (g n i))
    (p : ∀ n, ι n → ℝ≥0) (B T : ℕ → ℝ) (hT : ∀ n, 2*B n≤T n)
    (hf : ∀ n i y, f n i y≤B n)
    (mapped : ∀ n i, Measure.map F (μ.restrict {x | cell n x=i}) =
      ν.withDensity (fun y => (p n i:ℝ≥0∞)*ENNReal.ofReal (g n i y)))
    (summable_tail : (∑' n, ∑ i : ι n, 2*(p n i:ℝ≥0∞)*(∫⁻ y, ‖g n i y-f n i y‖ₑ ∂ν))≠∞) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, g n (cell n x) (F x) ≤ T n := by
  let E (n : ℕ) := {x | T n < g n (cell n x) (F x)}
  let E' (n : ℕ) (i : ι n) := {y | T n<g n i y}
  have bound n : μ (E n) ≤
      ∑ i : ι n, 2*(p n i:ℝ≥0∞)*(∫⁻ y, ‖g n i y-f n i y‖ₑ ∂ν) := by
    have incl : E n ⊆ ⋃ i, F ⁻¹' (E' n i) ∩ {x | cell n x=i} := by
      intro x hx
      exact mem_iUnion.mpr ⟨cell n x,hx,rfl⟩
    refine (measure_mono incl).trans ((measure_iUnion_le _).trans ?_)
    rw [tsum_fintype]
    apply Finset.sum_le_sum
    intro i _
    have hEi : MeasurableSet (E' n i) := measurableSet_lt measurable_const (hg n i)
    rw [←Measure.restrict_apply (hEi.preimage hF), ←Measure.map_apply hF hEi,mapped n i]
    exact density_tail ν (hg n i) (p n i) (hT n) (hf n i)
  have finite : (∑' n, μ (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top summable_tail (ENNReal.tsum_le_tsum bound)
  have close := ae_eventually_notMem finite
  filter_upwards [close] with x hx
  filter_upwards [hx] with n hn
  exact le_of_not_gt hn

/-- Using the band estimates only above a cutoff N(n) at least n is enough:
the weighted errors can be summed over all conditional scales without
charging a separate bound for each prefix. -/
theorem geometric_weighted_tail {K q : ℝ≥0∞} (hK : K≠∞) (hq : q<1)
    (N : ℕ → ℕ) (hN : ∀ n, n≤N n) (error : ℕ → ℝ≥0∞)
    (bounds : ∀ n, error n≤∑' j : ℕ, K*q^(N n+j)) :
    (∑' n, error n) ≠ ∞ := by
  have hq' : (1-q)⁻¹ ≠ ∞ := by
    exact ENNReal.inv_ne_top.mpr (tsub_pos_iff_lt.mpr hq).ne'
  have h (n : ℕ) : error n ≤ (K*(1-q)⁻¹)*q^n := by
    refine (bounds n).trans ?_
    have eq : (∑' j : ℕ, K*q^(N n+j)) = (K*q^(N n))*(1-q)⁻¹ := by
      simp only [pow_add,←mul_assoc,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    rw [eq,mul_right_comm]
    exact mul_le_mul_right (pow_le_pow_right_of_le_one' hq.le (hN n)) _
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum h)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hK hq') hq'

end ConditionalPowers.ConditionalTail
