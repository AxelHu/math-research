import ConditionalPowers.RetainedPowerBound
import ConditionalPowers.ActualOffsetClock
import Mathlib.Tactic
noncomputable section
open Set Real Finset
open scoped Classical
namespace ConditionalPowers.ActualOffsetRate
/-- Cost after selecting a real threshold in the tilted event. In
particular no favourable-offset witness with a fictitious high count
is needed when the orbit is short. -/
theorem cost {M J C η l γ:ℝ} {h:ℕ} (hh:0<h) (hM:1≤M) (hJ:0<J) (hC:1≤C)
    (hη:0<η) (hL:η≤l) (hγ:0≤γ) (hLoss:log C/((h:ℝ)*J)<η/4) (hMargin:2*l*γ<η/4) (r:ℕ):
    let N:=⌊log M/J⌋₊
    let L:=(N-r)/h
    let e:=(h:ℝ)*J*(l-η/3)
    C^L*exp (-e*((1-2*γ)*N/(h:ℝ)-1))≤exp e*exp (J*(l-η))*M^(-(l-η)) := by
  intro N L e
  have hh':0<(h:ℝ):=by exact_mod_cast hh
  have hC':0<C:=zero_lt_one.trans_le hC
  have hNt:log M≤J*((N:ℝ)+1):=(TrueStopHorizon.scale J M hJ hM).1
  have hlen:L*h≤N:=(Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have hn:(L:ℝ)≤(N:ℝ)/h:=(le_div_iff₀ hh').mpr (by exact_mod_cast hlen)
  have hc:=ConditionalPowers.offset_cost (l:=l) (γ:=γ) (η:=η) hη hγ hMargin hLoss
  have hin:=mul_le_mul_of_nonneg_right hc.le (mul_nonneg (Nat.cast_nonneg N) hJ.le)
  have h₄:=mul_le_mul_of_nonneg_right hn (log_nonneg hC)
  have eq:(N:ℝ)/h*log C=N*J*(log C/(h*J)):=by field_simp
  have eq':((1-2*γ)*(N:ℝ)/h-1)*e=N*J*((l-η/3)*(1-2*γ))-e:=by dsimp [e];field_simp
  rw [eq] at h₄
  have first:C^L*exp (-e*((1-2*γ)*(N:ℝ)/h-1))≤exp e*exp (-(N*J)*(l-η)):=by
    rw [←exp_log hC',←exp_nat_mul,←exp_add,←exp_add]
    apply exp_le_exp.mpr;nlinarith only [h₄,hin,eq']
  refine first.trans ?_
  rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simpa only [neg_mul] using HistoryCounting.residual_time_power N (zero_lt_one.trans_le hM) (sub_nonneg.mpr hL) hNt

theorem short {M J η l:ℝ} {h:ℕ} (hM:1≤M) (hJ:0<J) (hL:η≤l) (small:⌊log M/J⌋₊<h):
    1≤exp ((h:ℝ)*J*(l-η))*M^(-(l-η)) := by
  have hn:(⌊log M/J⌋₊:ℝ)+1≤h:=by exact_mod_cast small
  have hm:log M≤(h:ℝ)*J:=by
    have h:log M/J≤(h:ℝ):=(Nat.lt_floor_add_one _).le.trans hn
    exact (div_le_iff₀ hJ).mp h
  rw [rpow_def_of_pos (zero_lt_one.trans_le hM),←exp_add];apply one_le_exp
  nlinarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hL)]
#print axioms cost
#print axioms short
end ConditionalPowers.ActualOffsetRate
