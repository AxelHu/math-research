import ConditionalPowers.ConditionalMixtures
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric Filter Topology Set Real
open scoped ENNReal
namespace ConditionalPowers.OriginalReweightedDimension
open FibreMeasure
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
/-- Any absolutely continuous finite reweighting preserves the original exact dimension. The density can vanish or be unbounded. Compare both measures with their sum, then differentiate the smaller part at positive density. -/
theorem exact_of_ac (μ η:Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure η] {d:ℝ} (ed:exactLocal μ d) (ac:η≪μ):exactLocal η d:=by
  let τ:=μ+η
  have lμ:μ≤τ:=Measure.le_add_right le_rfl
  have lη:η≤τ:=Measure.le_add_left le_rfl
  have alocal:∀ᵐ z ∂η,Tendsto (localSlope τ z) (𝓝[>] 0) (𝓝 d):=ac.ae_le (ConditionalMixtures.ae_exact_on_part μ τ lμ ed)
  filter_upwards [alocal,ConditionalMixtures.part_comparison η τ lη,Measure.support_mem_ae (μ:=η),
    (Measure.absolutelyContinuous_of_le lη).ae_le (Measure.support_mem_ae (μ:=τ))] with z hz ⟨C,cp,hcmp⟩ hη hτ
  let a:ℝ:=1/2
  have ha:0<a:=by norm_num [a]
  have rid:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have pos:∀ᶠ r:ℝ in 𝓝[>] 0,0<r:=self_mem_nhdsWithin
  have scaled:Tendsto (fun r:ℝ=>a*r) (𝓝[>] 0) (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [mul_zero] using rid.const_mul a,pos.mono (fun _ h=>mul_pos ha h)⟩
  have small:∀ᶠ r:ℝ in 𝓝[>] 0,r<1:=rid.eventually_lt_const zero_lt_one
  have invlog:Tendsto (fun r:ℝ=>(log r)⁻¹) (𝓝[>] 0) (𝓝 0):=tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have weight:Tendsto (fun r:ℝ=>log a/log r+1) (𝓝[>] 0) (𝓝 1):=by
    simpa only [div_eq_mul_inv,mul_zero,zero_add] using (invlog.const_mul (log a)).add_const 1
  have offset:Tendsto (fun r:ℝ=>log C/log r) (𝓝[>] 0) (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using invlog.const_mul (log C)
  let hi:=fun r:ℝ=>localSlope τ z (a*r)*(log a/log r+1)-log C/log r
  have upper:Tendsto hi (𝓝[>] 0) (𝓝 d):=by simpa only [mul_one,sub_zero] using ((hz.comp scaled).mul weight).sub offset
  have positive (θ:Measure X) [IsFiniteMeasure θ] (ht:z∈θ.support) (r:ℝ) (hr:0<r):0<θ.real (ball z r):=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp ht _ (ball_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hz upper
  · filter_upwards [pos,small] with r hr hs
    have l:=Real.log_le_log (positive η hη r hr) (ENNReal.toReal_mono (measure_ne_top τ _) (lη (ball z r)))
    exact div_le_div_of_nonpos_of_le (log_neg hr hs).le l
  · filter_upwards [scaled.eventually hcmp,pos,small,scaled.eventually small] with r cmp hr hs ar
    have dar:0<a*r:=mul_pos ha hr
    have rr:2*(a*r)=r:=by dsimp [a];ring
    rw [rr] at cmp
    have h:=Real.log_le_log (positive τ hτ _ dar) cmp
    rw [Real.log_mul cp.ne' (positive η hη _ hr).ne'] at h
    have loga:=Real.log_mul ha.ne' hr.ne'
    have eq:hi r=(log (τ.real (ball z (a*r)))-log C)/log r:=by
      dsimp [hi,localSlope]
      have dx:log (a*r)≠0:=(log_neg dar ar).ne
      have dy:log r≠0:=(log_neg hr hs).ne
      have da:log a+log r≠0:=loga ▸ dx
      rw [loga];field_simp [dy,da]
    rw [eq]
    exact div_le_div_of_nonpos_of_le (log_neg hr hs).le (by linarith)
#print axioms exact_of_ac
end ConditionalPowers.OriginalReweightedDimension
