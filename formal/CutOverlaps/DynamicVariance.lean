import CutOverlaps.DynamicInnovations

/-! A rate independent of the selectors, via the second moment.
No union bound over policies is taken. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
variable {Ω : Type*} [M : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ℕ → MeasurableSpace Ω) (E : ℕ → Set Ω)
    (bounded : ∀ i, G i ≤ M) (incr : Monotone G)
    (known : ∀ i, MeasurableSet[G (i+1)] (E i))

include bounded known
theorem dev_square (m : ℕ) :
    Integrable (fun x => deviation μ G E m x ^ 2) μ := by
  have h := dev_int μ G E bounded known m
  simp only [sq]
  exact h.mul_bdd h.aestronglyMeasurable (bounded_dev μ G E bounded known m)

include incr
theorem variance (m : ℕ) :
    (∫ x, deviation μ G E m x ^ 2 ∂μ) ≤ m := by
  induction m with
  | zero => simp [deviation]
  | succ m ih =>
    let f := deviation μ G E m
    let g := delta μ G E m
    have e (x) : deviation μ G E (m+1) x ^ 2 = f x ^ 2 + 2*(f x*g x) + g x ^ 2 := by
      unfold f g deviation
      rw [sum_range_succ]
      ring
    have ig := delta_int μ G E bounded known m
    have bg := bounded_delta μ G E bounded known m
    have ig2 : Integrable (fun x => g x ^ 2) μ := by
      simp only [sq]
      exact ig.mul_bdd ig.aestronglyMeasurable bg
    have fg : Integrable (fun x => f x * g x) μ :=
      (dev_int μ G E bounded known m).mul_bdd ig.aestronglyMeasurable bg
    have bill : (∫ x, g x ^ 2 ∂μ) ≤ 1 := by
      refine (integral_mono_ae ig2 (integrable_const (1:ℝ)) ?_).trans_eq ?_
      · filter_upwards [bg] with x hx
        change g x ^ 2 ≤ 1
        rw [←sq_abs,←Real.norm_eq_abs]
        exact (pow_le_one₀ (norm_nonneg _) hx)
      rw [integral_const,probReal_univ,one_smul]
    have step : (∫ x, f x * g x ∂μ) = 0 := orthogonal μ G E bounded incr known m
    have if2 : Integrable (fun x => f x ^ 2) μ := dev_square μ G E bounded known m
    simp only [e]
    have joined : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ :=
      if2.add (fg.const_mul 2)
    rw [integral_add joined ig2,
      integral_add if2 (fg.const_mul 2),integral_const_mul,step,mul_zero,add_zero,
      Nat.cast_add,Nat.cast_one]
    exact add_le_add ih bill

theorem deviation_tail {ρ b : ℝ} (pos : 0 < ρ) {m : ℕ}
    (live : 0 < m) (size : 1 ≤ ρ^2*b*m) :
    μ.real {x | ρ*m ≤ deviation μ G E m x} ≤ b := by
  let f := deviation μ G E m
  have top := (mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[μ] fun x => f x ^ 2 from ae_of_all _ fun x => sq_nonneg _)
    (dev_square μ G E bounded known m) ((ρ*m)^2)).trans (variance μ G E bounded incr known m)
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr live
  apply le_of_mul_le_mul_left _ (show 0 < (ρ*m)^2 by positivity)
  have incl : {x | ρ*m ≤ f x} ⊆ {x | (ρ*m)^2 ≤ f x ^ 2} :=
    fun x h => pow_le_pow_left₀ (mul_pos pos mp).le (show ρ*m ≤ f x from h) 2
  exact ((mul_le_mul_of_nonneg_left (measureReal_mono incl) (sq_nonneg _)).trans top).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right size mp.le])

end CutOverlaps.Dictionary.Past.Dynamic
