import TerminalDensity.Endpoints

/-! The deficit at a typical common point. Instead of passing to
pointwise limits along special shifts we differentiate a countable
family of threshold indicators. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity

def below (A : ℝ → ℝ) (q : ℚ) (x : ℝ) : ℝ :=
  if A x < (q : ℝ) then 1 else 0

theorem Profile.below {A : ℝ → ℝ} (h : Profile A) (q : ℚ) :
    Profile (TerminalDensity.below A q) := by
  constructor
  · exact Measurable.ite (measurableSet_lt h.meas measurable_const) measurable_const measurable_const
  · intro x
    unfold TerminalDensity.below
    split <;> norm_num
  · intro x
    unfold TerminalDensity.below
    split <;> norm_num

namespace Row
variable {A G w : ℝ → ℝ} {b ρ : ℝ} (r : Row A G w b ρ)
include r

theorem threshold {t : ℝ} (ht : t ∈ Ioc 0 b) (hg : G t < 1)
    (hm : ∀ᵐ a : ℝ, Rule A G w b a t)
    {q : ℚ} (hq : 0 < (q : ℝ)) (hqa : (q : ℝ) < A t)
    (hd : HasDerivAt (prim (below A q)) (below A q t) t) : ρ ≤ G t - q := by
  let c := max 0 (G t - q)
  have ht0 := ht.1
  have ht1 := ht.2
  have hzero : below A q t = 0 := if_neg (not_lt.mpr hqa.le)
  rw [hzero] at hd
  have hr : ρ - c ≤ 0 := by
    apply left_slope hd ht0
    intro u hu
    have hw : ρ * (t - u) ≤ ∫ x in u..t, w (t - x) := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self]
      exact r.first _ ⟨sub_nonneg.mpr hu.2.le, (sub_le_self _ hu.1).trans ht1⟩
    have hi := (r.input.below q).ii u t
    have hj : IntervalIntegrable (fun _ => c) volume u t := intervalIntegrable_const
    have hiw := (r.shifts.comp (g := fun x => t - x) (measurable_const.sub measurable_id)).ii u t
    have hle : (∫ x in u..t, w (t - x)) ≤ ∫ x in u..t, below A q x + c := by
      apply mono_interval hu.2.le hiw (hi.add hj)
      filter_upwards [hm] with a ha
      intro hax
      have hc : 0 ≤ c := le_max_left _ _
      have hc' : G t - q ≤ c := le_max_right _ _
      dsimp only [below]
      split
      · linarith [r.shifts.top (t - a)]
      · rename_i hno
        by_cases hp : 0 < w (t - a)
        · have h := ha ⟨hu.1.trans hax.1.le, hax.2.le.trans ht1⟩ ⟨ht0.le, ht1⟩
            (hq.trans_le (le_of_not_gt hno)) hg hp
          linarith
        · linarith
    rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_const, smul_eq_mul,
      ← (r.input.below q).diff] at hle
    linarith
  have hm' : ρ ≤ max 0 (G t - q) := sub_nonpos.mp hr
  exact (le_max_iff.mp hm').resolve_left r.density.not_ge

theorem joint :
    ∀ᵐ t : ℝ, t ∈ outgoing A G w b → t ∈ incoming A G w b → ρ ≤ G t - A t := by
  have hrats : ∀ᵐ t : ℝ, ∀ q : ℚ, t ∈ Icc 0 b →
      HasDerivAt (prim (below A q)) (below A q t) t :=
    ae_all_iff.mpr fun q => (r.input.below q).deriv r.positive.le
  have hz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have he : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hrats, hz, he, r.sections_right, r.input.om.deriv r.positive.le,
    r.output.deriv r.positive.le] with t hrat ht0 htb hm hd hg
  intro ho hi
  have ht := r.out_range ho
  have h0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have h1 : t < b := lt_of_le_of_ne ht.2 htb
  by_cases heq : A t = 0
  · rw [heq, sub_zero]
    exact r.right_seed hi h1 (hg ht)
  by_cases hg1 : G t = 1
  · rw [hg1]
    exact r.left_seed ho h0 (hd ht)
  have hp := lt_of_le_of_ne (r.input.nn t) (Ne.symm heq)
  have hgt := lt_of_le_of_ne (r.output.top t) hg1
  by_contra! h
  obtain ⟨q, hq, hqa⟩ := exists_rat_btwn (max_lt hp (show G t - ρ < A t by linarith))
  have hr := r.threshold ⟨h0, ht.2⟩ hgt hm (max_lt_iff.mp hq).1 hqa (hrat q ht)
  linarith [(max_lt_iff.mp hq).2]

theorem dominates :
    ∀ᵐ t : ℝ, t ∈ Icc 0 b → A t ≤ G t := by
  filter_upwards [r.input_ae, r.output_ae, r.joint] with t ha hg hj
  intro ht
  by_cases ho : t ∈ outgoing A G w b
  · by_cases hi : t ∈ incoming A G w b
    · exact sub_nonneg.mp (r.density.le.trans (hj ho hi))
    · rw [ha ht hi]
      exact r.output.nn _
  · rw [hg ht ho]
    exact r.input.top _

end Row
end TerminalDensity
