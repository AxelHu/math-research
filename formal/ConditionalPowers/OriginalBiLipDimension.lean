import ConditionalPowers.FibreMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Real
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalBiLipDimension
open FibreMeasure
variable {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
theorem scaled (μ:Measure X) (x:X) (d:ℝ) (ed:Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 d)) {c:ℝ} (hc:0<c):
    Tendsto (fun r:ℝ=>log (μ.real (ball x (c*r)))/log r) (𝓝[>] 0) (𝓝 d):=by
  have rt:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have ct:Tendsto (fun r:ℝ=>c*r) (𝓝[>] 0) (𝓝 0):=by simpa using rt.const_mul c
  have pos:∀ᶠ r:ℝ in 𝓝[>] 0,0<r:=self_mem_nhdsWithin
  have scale:Tendsto (fun r:ℝ=>c*r) (𝓝[>] 0) (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨ct,pos.mono (fun _ h=>mul_pos hc h)⟩
  have ratio:Tendsto (fun r:ℝ=>log c/log r+1) (𝓝[>] 0) (𝓝 1):=by
    have inv:=tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
    simpa [div_eq_mul_inv] using (inv.const_mul (log c)).add_const 1
  have lim:=(ed.comp scale).mul ratio
  rw [mul_one] at lim
  apply lim.congr'
  filter_upwards [pos,ct.eventually_lt_const zero_lt_one,rt.eventually_lt_const zero_lt_one] with r hr sc small
  change (log (μ.real (ball x (c*r)))/log (c*r))*(log c/log r+1)=_
  have nc:log (c*r)≠0:=(log_neg (mul_pos hc hr) sc).ne
  rw [log_mul hc.ne' hr.ne'] at nc ⊢
  field_simp [nc,(log_neg hr small).ne]
theorem image [CompleteSpace X] [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] (μ:Measure X) [IsFiniteMeasure μ]
    (f:X→Y) {L H:ℝ≥0} (lf:LipschitzWith L f) (af:AntilipschitzWith H f) {d:ℝ} (ed:exactLocal μ d):exactLocal (μ.map f) d:=by
  let A:ℝ:=(L:ℝ)+1
  let B:ℝ:=(H:ℝ)+1
  have ap:0<A:=by dsimp [A];positivity
  have bp:0<B:=by dsimp [B];positivity
  have emb:MeasurableEmbedding f:=(af.isClosedEmbedding lf.uniformContinuous).measurableEmbedding
  rw [exactLocal,emb.ae_map_iff]
  filter_upwards [ed,Measure.support_mem_ae (μ:=μ)] with x hx xs
  have p (r:ℝ) (hr:0<r):0<μ.real (ball x r):=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp xs _ (ball_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  have bounds (r:ℝ) (hr:0<r):μ.real (ball x (A⁻¹*r))≤(μ.map f).real (ball (f x) r) ∧
      (μ.map f).real (ball (f x) r)≤μ.real (ball x (B*r)):=by
    have eq:(μ.map f).real (ball (f x) r)=μ.real (f ⁻¹' ball (f x) r):=by rw [Measure.real,Measure.map_apply lf.continuous.measurable measurableSet_ball];rfl
    rw [eq]
    constructor
    · refine measureReal_mono ?_ (measure_ne_top _ _);intro y hy
      have e:dist y x<r/A:=by simpa [div_eq_inv_mul] using mem_ball.mp hy
      have g:=(lt_div_iff₀ ap).mp e;have z:=lf.dist_le_mul y x
      apply mem_ball.mpr;dsimp [A] at g;nlinarith [dist_nonneg (x:=y) (y:=x)]
    · refine measureReal_mono ?_ (measure_ne_top _ _);intro y hy
      have e:dist (f y) (f x)<r:=hy;have z:=af.le_mul_dist y x
      apply mem_ball.mpr;dsimp [B];nlinarith [mul_nonneg H.coe_nonneg (sub_nonneg.mpr e.le)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (scaled μ x d hx bp) (scaled μ x d hx (inv_pos.mpr ap))
  all_goals filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with r r0 r1
  all_goals change 0<r at r0
  all_goals change r<1 at r1
  all_goals obtain ⟨a,b⟩:=bounds r r0
  · exact div_le_div_of_nonpos_of_le (Real.log_neg r0 r1).le (log_le_log ((p _ (mul_pos (inv_pos.mpr ap) r0)).trans_le a) b)
  · exact div_le_div_of_nonpos_of_le (Real.log_neg r0 r1).le (log_le_log (p _ (mul_pos (inv_pos.mpr ap) r0)) a)
#print axioms image
end ConditionalPowers.OriginalBiLipDimension
