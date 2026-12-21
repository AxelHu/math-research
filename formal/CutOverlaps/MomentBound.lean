import CutOverlaps.QuoteChain
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Pointwise bounds from the forecast moments. The exceptional
sets need not themselves be finite cells or even measurable. -/

noncomputable section
open Set MeasureTheory Filter
namespace CutOverlaps

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {M b : ℝ}

theorem Moment.tail (h : Moment μ f M) (b : ℝ) :
    μ.real {x | b < f x} ≤ M / Real.exp (b*Real.log 2) := by
  obtain ⟨u,it,cost,major⟩ := h
  have nn : 0 ≤ᶠ[ae μ] u := major.mono fun x hx => (Real.exp_pos _).le.trans hx
  have incl : {x | b < f x} ≤ᶠ[ae μ] {x | Real.exp (b*Real.log 2) ≤ u x} := by
    filter_upwards [major] with x hx
    exact fun hit => (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_of_lt hit) log_two_pos.le)).trans hx
  have le := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae incl)
  refine le.trans ((le_div_iff₀ (Real.exp_pos _)).mpr ?_)
  rw [mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg nn it _).trans cost

theorem geometric_exception {E : ℕ → Set Ω} {r : ℝ} (nn : 0 ≤ r) (lt : r < 1)
    (h : ∀ᶠ n : ℕ in atTop, μ.real (E n) ≤ r^n) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n := by
  obtain ⟨N,bound⟩ := eventually_atTop.1 h
  have sm : Summable (fun n => μ.real (E n)) := by
    apply (summable_nat_add_iff N).mp
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun n => bound _ (Nat.le_add_left N n))
      ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one nn lt))
  apply ae_eventually_notMem
  have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sm
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
  rw [←eq]
  exact ENNReal.ofReal_ne_top

theorem Moment.eventual {F : ℕ → Ω → ℝ} (nn : 0 ≤ M) (cost : M < Real.exp (b*Real.log 2))
    (h : ∀ᶠ n in atTop, Moment μ (F n) (M^n)) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, F n x ≤ n*b := by
  have pos := Real.exp_pos (b*Real.log 2)
  have le : ∀ᶠ n : ℕ in atTop,
      μ.real {x | n*b < F n x} ≤ (M/Real.exp (b*Real.log 2))^n := by
    filter_upwards [h] with n h
    rw [div_pow,←Real.exp_nat_mul,←mul_assoc]
    exact h.tail _
  have lt := (div_lt_one pos).mpr cost
  filter_upwards [geometric_exception (div_nonneg nn pos.le) lt le] with x hx
  exact hx.mono fun _ hn => le_of_not_gt hn

end CutOverlaps
