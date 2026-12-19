import ConditionalPowers.OriginalCantorSource
import ConditionalPowers.FibreMeasure
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric MeasureTheory Real
open scoped ENNReal
namespace ConditionalPowers.OriginalCantorDimension
open OriginalCantorCoding OriginalCantorSource FibreMeasure
theorem powers {r s:ℝ} (hr:0<r) (h:r^s=(2:ℝ)⁻¹) (n:ℕ):
    (r^n)^s=(2:ℝ)⁻¹^n:=by
  calc
    _=(r^s)^n:=by rw [←Real.rpow_natCast r n,←Real.rpow_mul hr.le,mul_comm (n:ℝ) s,Real.rpow_mul hr.le,Real.rpow_natCast]
    _=_:=by rw [h]
/-- Uniform Ahlfors bounds at every coded point, not a merely typical symbolic exponent. -/
theorem ahlfors {r s:ℝ} (hr:0<r) (cut:r<1/2) (hs:0<s) (rel:r^s=(2:ℝ)⁻¹)
    (x:Addr) {b:ℝ} (hb:0<b) (hb₁:b≤1-2*r):
    r^s*b^s ≤ (source r).real (ball (code r x) b) ∧
      (source r).real (ball (code r x) b) ≤ ((1-2*r)*r)^(-s)*b^s:=by
  have one:r<1:=by linarith
  have gap:0<1-2*r:=by linarith
  obtain ⟨n,ln,un⟩:=exists_nat_pow_near_of_lt_one hb (by linarith : b≤1) hr one
  obtain ⟨m,lm,um⟩:=exists_nat_pow_near_of_lt_one (div_pos hb gap) ((div_le_one gap).mpr hb₁) hr one
  constructor
  · have le: r^s * b^s ≤ (r^(n+1))^s:=by
      rw [pow_succ',Real.mul_rpow hr.le (pow_nonneg hr.le n)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le un hs.le) (Real.rpow_nonneg hr.le _)
    rw [powers hr rel] at le
    exact le.trans ((scales hr cut x (n+1)).1 ln)
  · have bnd:= (scales hr cut x m).2 (show b≤(1-2*r)*r^m by nlinarith [(div_le_iff₀ gap).mp um])
    rw [←powers hr rel] at bnd
    have less:r^m≤b/((1-2*r)*r):=by
      apply (le_div_iff₀ (mul_pos gap hr)).mpr
      rw [pow_succ] at lm
      nlinarith [(lt_div_iff₀ gap).mp lm]
    have le:=Real.rpow_le_rpow (pow_nonneg hr.le _) less hs.le
    rw [Real.div_rpow hb.le (mul_nonneg gap.le hr.le),div_eq_inv_mul,←Real.rpow_neg (mul_nonneg gap.le hr.le)] at le
    exact bnd.trans le
theorem slope {Z:Type*} [MetricSpace Z] [MeasurableSpace Z] {μ:Measure Z} (x:Z) (s c C:ℝ) (hc:0<c) (hC:0<C)
    (h:∀ᶠ r in 𝓝[>] 0,c*r^s≤μ.real (ball x r) ∧ μ.real (ball x r)≤C*r^s):
    Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 s):=by
  have small:Tendsto (fun r:ℝ=>(log r)⁻¹) (𝓝[>] 0) (𝓝 0):=tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have lim (a:ℝ):Tendsto (fun r:ℝ=>log a/log r+s) (𝓝[>] 0) (𝓝 s):=by
    simpa only [div_eq_mul_inv,mul_zero,zero_add] using (small.const_mul (log a)).add_const s
  have gt:∀ᶠ v:ℝ in 𝓝[>] 0,0<v:=self_mem_nhdsWithin
  have lt:∀ᶠ v:ℝ in 𝓝[>] 0,v<1:=eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim C) (lim c)
  all_goals filter_upwards [h,gt,lt] with v hv pos one
  all_goals have val:0<μ.real (ball x v):=(mul_pos hc (rpow_pos_of_pos pos _)).trans_le hv.1
  all_goals have neg:=log_neg pos one
  · have hlog:=log_le_log val hv.2
    rw [log_mul hC.ne' (rpow_pos_of_pos pos _).ne',log_rpow pos] at hlog
    rw [localSlope,le_div_iff_of_neg neg];field_simp [neg.ne];nlinarith
  · have hlog:=log_le_log (mul_pos hc (rpow_pos_of_pos pos _)) hv.1
    rw [log_mul hc.ne' (rpow_pos_of_pos pos _).ne',log_rpow pos] at hlog
    rw [localSlope,div_le_iff_of_neg neg];field_simp [neg.ne];nlinarith
theorem exact {r s:ℝ} (hr:0<r) (cut:r<1/2) (hs:0<s) (rel:r^s=(2:ℝ)⁻¹):exactLocal (source r) s:=by
  filter_upwards [carried hr.le (by linarith : r<1)] with y hy
  obtain ⟨x,rfl⟩:=hy
  apply slope (μ:=source r) _ s (r^s) (((1-2*r)*r)^(-s)) (rpow_pos_of_pos hr _) (rpow_pos_of_pos (by nlinarith) _)
  have br:∀ᶠ b:ℝ in 𝓝[>] 0,b<1-2*r:=eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith))
  filter_upwards [br,self_mem_nhdsWithin] with b hi lo;exact ahlfors hr cut hs rel x lo hi.le
#print axioms ahlfors
#print axioms exact
end ConditionalPowers.OriginalCantorDimension
