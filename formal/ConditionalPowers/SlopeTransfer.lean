import ConditionalPowers.FibreMeasure
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The local lower-dimension calculation following the conditional ball
bound in Section 5. This statement does not construct the conditional
law or perform measure differentiation of the restricted pieces. -/

noncomputable section
open MeasureTheory Metric Filter Topology Set Real

namespace ConditionalPowers.SlopeTransfer

open FibreMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

private lemma scale_nhdsGT {C : ℝ} (hC : 0<C) :
    Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h'.const_mul C
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨h,(show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).mono fun r hr => mul_pos hC hr⟩

private lemma inv_log_limit : Tendsto (fun r : ℝ => (log r)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  exact tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero

/-- A ball bound with loss r^(-s) transfers exact source slope d to
lower target slope at least d-s. Both measures may have arbitrary finite
mass, and the fixed constants in the ball bound need not be one. -/
theorem lower_slope_of_ball_bound (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {z : X} (hμ : z ∈ μ.support) (hν : z ∈ ν.support) {C D s d : ℝ}
    (hC : 0<C) (hD : 0<D)
    (source : Tendsto (localSlope μ z) (𝓝[>] 0) (𝓝 d))
    (bound : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ν.real (ball z r)≤D*r^(-s)*μ.real (ball z (C*r))) :
    ∀ b<d-s, ∀ᶠ r : ℝ in 𝓝[>] 0, b<localSlope ν z r := by
  intro b hb
  have scale := scale_nhdsGT hC
  have s' : Tendsto (fun r => localSlope μ z (C*r)) (𝓝[>] (0:ℝ)) (𝓝 d) := source.comp scale
  have w := inv_log_limit
  have h₁ : Tendsto (fun r => log D / log r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using w.const_mul (log D)
  have h₂ : Tendsto (fun r => log C / log r + 1) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [div_eq_mul_inv,mul_zero,zero_add] using (w.const_mul (log C)).add_const 1
  have hlower : Tendsto (fun r => log D/log r - s + localSlope μ z (C*r)*(log C/log r+1))
      (𝓝[>] (0:ℝ)) (𝓝 (d-s)) := by
    have H := (h₁.sub_const s).add (s'.mul h₂)
    rw [zero_sub,mul_one,add_comm (-s) d,←sub_eq_add_neg] at H
    exact H
  have rpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r := self_mem_nhdsWithin
  have rlt : ∀ᶠ r in 𝓝[>] (0:ℝ), r<1 :=
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds
  have scale_lt : ∀ᶠ r in 𝓝[>] (0:ℝ), C*r<1 :=
    (scale.mono_right nhdsWithin_le_nhds).eventually_lt_const zero_lt_one
  filter_upwards [bound,hlower.eventually_const_lt hb,rpos,rlt,scale_lt] with r hr hl hp h₀ h₀'
  have mulpos := mul_pos hC hp
  have u : 0<μ.real (ball z (C*r)) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hμ _ (ball_mem_nhds _ mulpos)).ne'
      (measure_ne_top _ _)
  have v : 0<ν.real (ball z r) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hν _ (ball_mem_nhds _ hp)).ne'
      (measure_ne_top _ _)
  have pr : 0<r^(-s) := rpow_pos_of_pos hp _
  have logineq := (log_le_log_iff v (mul_pos (mul_pos hD pr) u)).mpr hr
  rw [log_mul (mul_ne_zero hD.ne' pr.ne') u.ne',log_mul hD.ne' pr.ne',log_rpow hp] at logineq
  have den := log_neg hp h₀
  have den' := log_neg mulpos h₀'
  apply hl.trans_le
  rw [localSlope,localSlope]
  have e : log (C*r) = log C+log r := log_mul hC.ne' hp.ne'
  have align : log D / log r - s + log (μ.real (ball z (C*r))) / log (C*r)*(log C/log r+1) =
      (log D + -s*log r + log (μ.real (ball z (C*r))))/log r := by
    have hn : log C+log r≠0 := e ▸ den'.ne
    rw [e]
    field_simp [den.ne,hn]
    ring
  rw [align]
  exact div_le_div_of_nonpos_of_le den.le logineq

end ConditionalPowers.SlopeTransfer
