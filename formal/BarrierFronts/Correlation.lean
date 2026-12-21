import BarrierFronts.Test

/-!
# Integrated translation bound

The comparison uses an auxiliary sine on a slightly longer interval.
It applies to the step functions that occur for atomic walks and
does not need pointwise differentiability.
-/

namespace BarrierFronts.Test

open Real MeasureTheory Set Filter

noncomputable section

variable {W : ℝ} (F : Test W)

def A (d x : ℝ) := right W d x * F.f x ^ 2

def B (d x : ℝ) := left W d x * F.f x ^ 2

theorem components {d : ℝ} (hw : 0 < W) (hd : d ≠ 0) (x : ℝ) :
    0 ≤ F.A d x ∧ 0 ≤ F.B d x ∧
    F.A d x + F.B d x = 2*cos (angle W d) * F.f x ^ 2 := by
  unfold A B
  by_cases h : x ∈ Icc 0 W
  · obtain ⟨ha,hb,he⟩ := weights hw hd h
    exact ⟨mul_nonneg ha (sq_nonneg _),mul_nonneg hb (sq_nonneg _),
      by rw [← add_mul,he]⟩
  · simp [F.outside x h]

theorem component_integrals {d : ℝ} (hw : 0 < W) (hd : d ≠ 0) :
    Integrable (F.A d) ∧ Integrable (F.B d) := by
  have hma : Measurable (F.A d) := by
    unfold A
    apply Measurable.mul _ (F.measurable.pow_const 2)
    unfold right mode
    fun_prop
  have hmb : Measurable (F.B d) := by
    unfold B
    apply Measurable.mul _ (F.measurable.pow_const 2)
    unfold left mode
    fun_prop
  have htotal (x : ℝ) : F.A d x + F.B d x ≤ 2 * F.f x^2 := by
    rw [(F.components hw hd x).2.2]
    exact mul_le_mul_of_nonneg_right (by linarith [cos_le_one (angle W d)]) (sq_nonneg _)
  constructor
  · apply (F.integrable_sq.const_mul 2).mono' hma.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (F.components hw hd x).1]
    exact (le_add_of_nonneg_right (F.components hw hd x).2.1).trans (htotal x)
  · apply (F.integrable_sq.const_mul 2).mono' hmb.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (F.components hw hd x).2.1]
    exact (le_add_of_nonneg_left (F.components hw hd x).1).trans (htotal x)

private theorem two_terms {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    2 * (a*b) ≤ u / v * a ^ 2 + v / u * b ^ 2 := by
  field_simp
  linarith only [sq_nonneg (u*a-v*b)]

theorem adjacent {d : ℝ} (hw : 0 < W) (hd : d ≠ 0) (x : ℝ) :
    2 * (F.f x * F.f (x+d)) ≤ F.A d x + F.B d (x+d) := by
  have hn := add_nonneg (F.components hw hd x).1 (F.components hw hd (x+d)).2.1
  by_cases hx : x ∈ Icc 0 W
  · by_cases hx' : x+d ∈ Icc 0 W
    · rw [A,B,right,left,add_sub_cancel_right]
      exact two_terms (mode_pos hw hd hx') (mode_pos hw hd hx) _ _
    · rw [F.outside _ hx',mul_zero,mul_zero]
      exact hn
  · rw [F.outside _ hx,zero_mul,mul_zero]
    exact hn

theorem correlation_le (hw : 0 < W) (d : ℝ) :
    F.correlation d ≤ cos (angle W d) * F.energy := by
  by_cases hd : d = 0
  · simp [hd,angle,correlation,energy,sq]
  obtain ⟨ha,hb⟩ := F.component_integrals hw hd
  have hb' : Integrable (fun x ↦ F.B d (x+d)) :=
    (measurePreserving_add_right volume d).integrable_comp_of_integrable hb
  have he : (∫ x, 2 * (F.f x * F.f (x+d))) ≤ ∫ x, F.A d x + F.B d (x+d) :=
    integral_mono ((F.integrable_product d).const_mul _) (ha.add hb') (F.adjacent hw hd)
  rw [integral_const_mul,integral_add ha hb',integral_add_right_eq_self,
      ← integral_add ha hb] at he
  have hc : (fun x ↦ F.A d x + F.B d x) =
      fun x ↦ 2 * cos (angle W d) * F.f x ^ 2 := funext fun x ↦ (F.components hw hd x).2.2
  rw [hc,integral_const_mul] at he
  unfold correlation energy
  linarith only [he]

theorem correlation_small_shift (hw : 0 < W) {U d : ℝ} (hh : |d| ≤ 2*U) :
    F.correlation d ≤ (1-(π/(W+8*U))^2 / 2*d^2)* F.energy :=
  (F.correlation_le hw d).trans (mul_le_mul_of_nonneg_right (cosine_gap hw hh) F.nonneg)

end

end BarrierFronts.Test
