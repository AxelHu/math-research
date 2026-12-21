import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# A compact moment test for the critical tilt

The limiting integer moments are those of the product of two
independent uniform variables. A polynomial growing on a small
rectangle certifies positive limiting mass inside any open interval.
-/

namespace LabelledTrees

open MeasureTheory Polynomial Filter Set

noncomputable section

def sectionMean (P : ℝ[X]) (x : ℝ) :=
  ∫ y in (0 : ℝ)..1, P.eval (x*y)

def squareMean (P : ℝ[X]) := ∫ x in (0 : ℝ)..1, sectionMean P x

theorem sectionMean_add (P Q : ℝ[X]) :
    sectionMean (P + Q) = fun x ↦ sectionMean P x + sectionMean Q x := by
  ext x
  have hc (R : ℝ[X]) : Continuous (fun y ↦ R.eval (x*y)) :=
    R.continuous.comp (continuous_const.mul continuous_id)
  simp only [sectionMean, eval_add]
  exact intervalIntegral.integral_add ((hc P).intervalIntegrable _ _)
    ((hc Q).intervalIntegrable _ _)

theorem sectionMean_monomial (j : ℕ) (a : ℝ) :
    sectionMean (monomial j a) = fun x ↦ a * x ^ j * (1 / (j + 1 : ℝ)) := by
  ext x
  simp only [sectionMean, eval_monomial, mul_pow, ← mul_assoc]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

theorem sectionMean_continuous (P : ℝ[X]) : Continuous (sectionMean P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [sectionMean_add]; exact hp.add hq
  | monomial j a => rw [sectionMean_monomial]; fun_prop

theorem squareMean_add (P Q : ℝ[X]) :
    squareMean (P + Q) = squareMean P + squareMean Q := by
  unfold squareMean
  rw [sectionMean_add]
  exact intervalIntegral.integral_add ((sectionMean_continuous P).intervalIntegrable _ _)
    ((sectionMean_continuous Q).intervalIntegrable _ _)

theorem squareMean_monomial (j : ℕ) (a : ℝ) :
    squareMean (monomial j a) = a * (1 / (1 + (j : ℝ))^2) := by
  unfold squareMean
  rw [sectionMean_monomial, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (by omega : j + 1 ≠ 0), sub_zero, add_comm (j : ℝ) 1]
  field_simp

private theorem window_bound {f : ℝ → ℝ} {a b d : ℝ} (hc : Continuous f)
    (hf : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ u ∈ Icc a b, d ≤ f u) :
    (b - a) * d ≤ ∫ u in (0 : ℝ)..1, f u := by
  have hp : 0 ≤ᶠ[ae (volume.restrict (Ioc (0 : ℝ) 1))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hf _ ⟨hx.1.le, hx.2⟩
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_const (y := d)).intervalIntegrable _ _) (hc.intervalIntegrable _ _) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  exact h1.trans (intervalIntegral.integral_mono_interval ha hab hb hp
    (hc.intervalIntegrable _ _))

private theorem rectangle_bound (P : ℝ[X]) {m ρ d : ℝ} (hρ : 0 ≤ ρ)
    (hm : 0 ≤ m) (hm' : m + ρ ≤ 1)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ P.eval x)
    (hp' : ∀ x ∈ Icc (m-ρ) (m+ρ), d ≤ P.eval x) :
    ρ ^ 2 * d ≤ squareMean P := by
  have hpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      0 ≤ P.eval (x * y) :=
    hp _ ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩
  have hsec (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ sectionMean P x :=
    intervalIntegral.integral_nonneg zero_le_one (hpos x hx)
  have hl (x : ℝ) (hx : x ∈ Icc (1 - ρ) 1) : ρ * d ≤ sectionMean P x := by
    have hx0 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hc : Continuous (fun y ↦ P.eval (x*y)) :=
      P.continuous.comp (continuous_const.mul continuous_id)
    rw [show ρ * d = (m + ρ - m) * d by ring]
    apply window_bound hc (hpos x hx0) hm (by linarith) hm'
    intro y hy
    apply hp'
    constructor
    · have hu : x * m ≤ x * y := mul_le_mul_of_nonneg_left hy.1 hx0.1
      nlinarith [hx.1]
    · exact (mul_le_of_le_one_left (hm.trans hy.1) hx.2).trans hy.2
  rw [show ρ ^ 2 * d = (1 - (1 - ρ)) * (ρ * d) by ring]
  exact window_bound (sectionMean_continuous P) hsec (by linarith) (by linarith)
    le_rfl hl

/-- A bounded test that is at most one outside the desired interval
but has product-uniform mean strictly above one. -/
theorem polynomial_window {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) :
    ∃ (P : ℝ[X]) (B : ℝ), 0 < B ∧ 1 < squareMean P ∧
      ∀ x ∈ Icc (0 : ℝ) 1, P.eval x ≤ B ∧ (x ∉ Ioo l r → P.eval x ≤ 1) := by
  let m := (l + r) / 2
  let ρ := (r - l) / 4
  have hp : 0 < ρ := by unfold ρ; linarith
  have hp' : ρ ≤ 1 / 4 := by unfold ρ; linarith
  have hml : l = m - 2 * ρ := by unfold m ρ; ring
  have hmr : r = m + 2 * ρ := by unfold m ρ; ring
  have hm : 0 ≤ m := by linarith
  let δ := 1 - (2 * ρ)^2
  let σ := 1 - ρ^2
  have hd : 0 < δ := by unfold δ; nlinarith
  have hds : 1 < σ / δ := (one_lt_div hd).mpr (by unfold σ δ; nlinarith)
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hds).eventually
    (eventually_gt_atTop (1 / ρ^2))).exists
  let P := ((1 - (X - C m)^2) * C δ⁻¹)^k
  have he (x : ℝ) : P.eval x = ((1 - (x-m)^2) / δ)^k := by
    simp only [P, eval_pow, eval_mul, eval_sub, eval_one, eval_X, eval_C, div_eq_mul_inv]
  have hbase (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ (1 - (x-m)^2) / δ := by
    apply div_nonneg _ hd.le
    have h1 : 0 ≤ 1 + (x - m) := by linarith [hx.1]
    have h2 : 0 ≤ 1 - (x - m) := by linarith [hx.2]
    nlinarith [mul_nonneg h1 h2]
  refine ⟨P, (1 / δ)^k, by positivity, ?_, ?_⟩
  · apply lt_of_lt_of_le (b := ρ^2 * (σ / δ)^k)
    · rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < ρ^2)).mp hk
    apply rectangle_bound P hp.le hm (by linarith)
    · intro x hx
      rw [he]
      exact pow_nonneg (hbase x hx) _
    · intro x hx
      rw [he]
      apply pow_le_pow_left₀ (zero_lt_one.trans hds).le
      apply div_le_div_of_nonneg_right _ hd.le
      unfold σ
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  · intro x hx
    rw [he]
    refine ⟨pow_le_pow_left₀ (hbase x hx)
      (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hd.le) k, ?_⟩
    intro hx'
    apply pow_le_one₀ (hbase x hx)
    apply (div_le_one hd).mpr
    unfold δ
    by_cases hal : l < x
    · have hxr : r ≤ x := le_of_not_gt fun ht ↦ hx' ⟨hal, ht⟩
      nlinarith [show 2*ρ ≤ x-m by linarith]
    · nlinarith [show 2*ρ ≤ m-x by linarith]

end

end LabelledTrees
