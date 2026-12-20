import SliceOscillations.Averages.Offsets

/-! One full set of observations works for every bounded closed interval,
including singletons. The intervals may be chosen after the observation. -/
noncomputable section
set_option maxHeartbeats 340000
namespace SliceOscillations.Averages.Intervals

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open Offsets Projection

def Law (v : Circle) (y : ℝ) : Prop :=
  ∀ l u : ℝ, l ≤ u → Tendsto (interval v y l u) atTop (𝓝 ((u-l)*Offsets.density v y))

theorem extend {v : Circle} {y : ℝ} (h : ∀ l u : ℚ, l < u →
    Tendsto (interval v y l u) atTop (𝓝 (((u:ℝ)-l)*Offsets.density v y))) : Law v y := by
  intro l u hlu
  let f := Offsets.density v y
  have hf : 0 ≤ f := ENNReal.toReal_nonneg
  have z : Tendsto r atTop (𝓝 0) := shrinks.mono_right nhdsWithin_le_nhds
  have z2 : Tendsto (fun k => 2*r k) atTop (𝓝 0) := by simpa using z.const_mul 2
  have small (k : ℕ) : 0 < r k := mul_pos (by norm_num) (rad_pos k)
  have lo : Tendsto (fun k => (u-l-2*r k)*f) atTop (𝓝 ((u-l)*f)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := u-l)).sub z2).mul_const f
  have hi : Tendsto (fun k => (u-l+2*r k)*f) atTop (𝓝 ((u-l)*f)) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := u-l)).add z2).mul_const f
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · by_cases neg : b < 0
    · exact Eventually.of_forall fun n => neg.trans_le
        (by unfold interval OffsetCount.mass; positivity)
    have pos : 0 < u-l := by
      have good := (not_lt.mp neg).trans_lt hb
      exact pos_of_mul_pos_left good hf
    obtain ⟨k,hk,sep⟩ := ((lo.eventually (lt_mem_nhds hb)).and
      (z2.eventually (gt_mem_nhds pos))).exists
    obtain ⟨p,ph,pb⟩ := exists_rat_btwn (show l < l+r k by linarith [small k])
    obtain ⟨q,qb,qh⟩ := exists_rat_btwn (show u-r k < u by linarith [small k])
    have pq : p < q := by exact_mod_cast (show (p:ℝ) < q by linarith)
    have g := hk.trans_le (mul_le_mul_of_nonneg_right
      (by linarith : u-l-2*r k ≤ (q:ℝ)-p) hf)
    filter_upwards [(h p q pq).eventually (lt_mem_nhds g)] with n hn using
      hn.trans_le (Offsets.mono ph.le qh.le v y n)
  obtain ⟨k,hk⟩ := (hi.eventually (gt_mem_nhds hb)).exists
  obtain ⟨p,pb,ph⟩ := exists_rat_btwn (show l-r k < l by linarith [small k])
  obtain ⟨q,qh,qb⟩ := exists_rat_btwn (show u < u+r k by linarith [small k])
  have pq : p < q := by exact_mod_cast (show (p:ℝ) < q by linarith)
  have g := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by linarith : (q:ℝ)-p ≤ u-l+2*r k) hf) hk
  filter_upwards [(h p q pq).eventually (gt_mem_nhds g)] with n hn using
    lt_of_le_of_lt (Offsets.mono ph.le qh.le v y n) hn

theorem all : ∀ᵐ θ ∂angles, ∀ᵐ y ∂volume, Law (Circle.exp θ) y := by
  filter_upwards [Offsets.rational] with θ h
  filter_upwards [h] with y hy using extend hy

end SliceOscillations.Averages.Intervals
