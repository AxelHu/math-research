import TerminalDensity.LocalAdd.ArrayRow
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Actual row integrals and their global majorants. Both iterated integrals
are integrable, even though the upper endpoint of the inner row varies. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd.ArrayTransfer

variable {A B m : ℝ → ℝ} {N p i u : ℕ} {α : ℕ → ℝ} {R : ℕ → ℕ}
  {E : ℕ → ℝ} {ε x y : ℝ}

theorem entry_profile (ha : Profile A) (hb : Profile B) (hm : Profile m) (y : ℝ) :
    Profile (fun x => A x * m y * (1-B (2*y-x))) := by
  refine ⟨(ha.meas.mul measurable_const).mul
    (hb.om.meas.comp (measurable_const.sub measurable_id)), ?_, ?_⟩
  · exact fun x => mul_nonneg (mul_nonneg (ha.nn x) (hm.nn y)) (hb.om.nn _)
  · intro x
    exact (mul_le_of_le_one_right (mul_nonneg (ha.nn x) (hm.nn y)) (hb.om.top _)).trans
      ((mul_le_of_le_one_right (ha.nn x) (hm.top y)).trans (ha.top x))

theorem rows_integrable (ha : Profile A) (hb : Profile B) (hm : Profile m) :
    IntegrableOn (fun y => ∫ x in (0 : ℝ)..y, A x * m y * (1-B (2*y-x))) (Ico 0 1) := by
  let S := {z : ℝ × ℝ | 0 ≤ z.2 ∧ z.2 < z.1}
  let g := S.indicator (fun z : ℝ × ℝ => A z.2 * m z.1 * (1-B (2*z.1-z.2)))
  have hs : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hg : Measurable g := (((ha.meas.comp measurable_snd).mul
    (hm.meas.comp measurable_fst)).mul
      (hb.om.meas.comp ((measurable_const.mul measurable_fst).sub measurable_snd))).indicator hs
  have hrow (v : ℝ) (hv : 0 ≤ v) :
      (∫ x, g (v,x)) = ∫ x in (0 : ℝ)..v, A x * m v * (1-B (2*v-x)) := by
    rw [intervalIntegral.integral_of_le hv, ← integral_Ico_eq_integral_Ioc,
      ← integral_indicator measurableSet_Ico]
    rfl
  have hint : IntegrableOn (fun y => ∫ x, g (y,x)) (Ico (0 : ℝ) 1) := by
    refine IntegrableOn.of_bound measure_Ico_lt_top
      hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
    rw [hrow v hv.1]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := v) (fun x _ => (entry_profile ha hb hm v).bound x)
    simpa only [sub_zero, abs_of_nonneg hv.1, one_mul, mul_one] using
      h.trans (show 1 * |v - 0| ≤ 1 by simpa [abs_of_nonneg hv.1] using hv.2.le)
  exact hint.congr_fun (fun _ hv => hrow _ hv.1) measurableSet_Ico

def rowBudget (N p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ) (E : ℕ → ℝ) (ε : ℝ) (u : ℕ) : ℝ :=
  (4*ε + ((∑ k ∈ Finset.Ico 1 u, fee p α R E u k) + 2*arrayTV N α)) / (N : ℝ)

theorem rowBudget_nn (he : 0 < ε) (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1)
    (N p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ) (u : ℕ) :
    0 ≤ rowBudget N p α R E ε u := by
  have hh := Finset.sum_nonneg (s := Finset.Ico 1 u) (fun k _ => fee_nn hE p α R u k)
  have ht : 0 ≤ arrayTV N α := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold rowBudget
  positivity

theorem majorant_int (N p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ) (E : ℕ → ℝ)
    (ε : ℝ) (u : ℕ) (y : ℝ) : Integrable (majorant N p α R E ε u y) :=
  (charge_int _ _ _ _).add
    (((charge_int _ _ _ _).comp_sub_left (2*y)).add
      ((charge_int _ _ _ _).add (charge_int _ _ _ _)))

theorem majorant_le (hn : 0 < N) (he : 0 < ε) (p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ)
    (E : ℕ → ℝ) (u : ℕ) (y : ℝ) :
    (∫ x, majorant N p α R E ε u y x) ≤ rowBudget N p α R E ε u := by
  have h₁ := charge_int N (edges u) id (fun _ => ε)
  have h₂ : Integrable (reflected N p α R E u) := charge_int _ _ _ _
  have h₃ := charge_int N (Finset.range N) id (jump α)
  have h₄ := charge_int N (Finset.range N) Nat.succ (jump α)
  have hv : Integrable (variation N α) := h₃.add h₄
  have hsum : Integrable (fun x => reflected N p α R E u (2*y-x) + variation N α x) :=
    (h₂.comp_sub_left (2*y)).add hv
  unfold majorant
  rw [integral_add h₁ hsum,
    integral_add (h₂.comp_sub_left (2*y)) hv, integral_sub_left_eq_self]
  unfold variation reflected rowBudget
  rw [integral_add h₃ h₄, charge_sum hn, charge_sum hn, charge_sum hn, charge_sum hn,
    Finset.sum_const, nsmul_eq_mul, ← add_div, ← add_div, ← add_div]
  have hc : ((edges u).card : ℝ) ≤ 4 := by exact_mod_cast edges_card u
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  change ((edges u).card : ℝ) * ε + (_ + (arrayTV N α + arrayTV N α)) ≤ _
  rw [← two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hc he.le) le_rfl

end TerminalDensity.LocalAdd.ArrayTransfer
