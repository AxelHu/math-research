import ConditionalPowers.FibreMeasure
import Mathlib.Tactic
noncomputable section
open Set Filter Topology Real Metric MeasureTheory
namespace ConditionalPowers.OriginalDustSlope
open FibreMeasure
/-- Distinct upper power estimates at every subcritical exponent, and a single lower linear estimate, suffice for true local dimension one. The constants need not be uniform in the exponent. -/
theorem one {μ:Measure ℝ} [IsFiniteMeasure μ] (x:ℝ)
    (low:∀ r:ℝ,0<r → r≤1 → r/12≤μ.real (ball x r))
    (cap:∀ s:ℝ,0≤s → s<1 → ∃ C:ℝ,0<C ∧ ∀ r:ℝ,0<r → r≤1 → μ.real (ball x r)≤C*r^s):
    Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 1):=by
  have small:Tendsto (fun r:ℝ=>(log r)⁻¹) (𝓝[>] 0) (𝓝 0):=tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero
  have lim (a s:ℝ):Tendsto (fun r:ℝ=>log a/log r+s) (𝓝[>] 0) (𝓝 s):=by
    simpa only [div_eq_mul_inv,mul_zero,zero_add] using (small.const_mul (log a)).add_const s
  have gt:∀ᶠ v:ℝ in 𝓝[>] 0,0<v:=self_mem_nhdsWithin
  have lt:∀ᶠ v:ℝ in 𝓝[>] 0,v<1:=eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨s,sz,sl⟩:=exists_between (max_lt hz zero_lt_one)
    obtain ⟨C,cp,bnd⟩:=cap s ((le_max_right _ _).trans sz.le) sl
    have close:∀ᶠ r:ℝ in 𝓝[>] 0,z<log C/log r+s:=(lim C s).eventually (lt_mem_nhds ((le_max_left _ _).trans_lt sz))
    filter_upwards [gt,lt,close] with r pos one h
    have val:0<μ.real (ball x r):=(by positivity:0<r/12).trans_le (low r pos one.le)
    have hlog:=log_le_log val (bnd r pos one.le)
    rw [log_mul cp.ne' (rpow_pos_of_pos pos _).ne',log_rpow pos] at hlog
    have neg:=log_neg pos one
    apply h.trans_le
    rw [localSlope,le_div_iff_of_neg neg];field_simp [neg.ne];nlinarith
  · intro z hz
    have close:∀ᶠ r:ℝ in 𝓝[>] 0,log (1/12:ℝ)/log r+1<z:=(lim (1/12) 1).eventually (gt_mem_nhds hz)
    filter_upwards [gt,lt,close] with r pos one h
    have hlog:=log_le_log (by positivity:0<r/12) (low r pos one.le)
    rw [show r/12=(1/12:ℝ)*r from by ring,log_mul (by norm_num) pos.ne'] at hlog
    have neg:=log_neg pos one
    apply lt_of_le_of_lt _ h
    rw [localSlope,div_le_iff_of_neg neg];field_simp [neg.ne];nlinarith
#print axioms one
end ConditionalPowers.OriginalDustSlope
