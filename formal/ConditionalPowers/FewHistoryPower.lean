import ConditionalPowers.HistoryCounting
import Mathlib.Tactic
noncomputable section
open Real Filter Topology
namespace ConditionalPowers.FewHistoryPower
/-- Choose a common time step *after* fixing both source families and
their cap and deletion constants. It is independent of the final scale. -/
theorem step (g h e f τ K d:ℝ) (hg:0<g) (hh:0<h) (hτ:0<τ) (hd:0<d) :
    ∃ J:ℝ,0<J ∧ e*exp (-g*J)+f*exp (-h*J)≤τ/2 ∧ log (3*K)≤J*d/2 := by
  have zero (a:ℝ) (ha:0<a):Tendsto (fun J:ℝ=>exp (-a*J)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have hsum:Tendsto (fun J:ℝ=>e*exp (-g*J)+f*exp (-h*J)) atTop (𝓝 0):=by
    simpa using ((zero g hg).const_mul e).add ((zero h hh).const_mul f)
  have ht:=hsum.eventually_le_const (show 0<τ/2 by positivity)
  obtain ⟨J,hJ,hs,hl⟩:=((eventually_gt_atTop (0:ℝ)).and (ht.and (eventually_ge_atTop (2*log (3*K)/d)))).exists
  refine ⟨J,hJ,hs,?_⟩;have q:=(div_le_iff₀ hd).mp hl;linarith

/-- Convert the three exponential errors of the actual path proof to
a single uniform physical power, including the last incomplete block.
The leading factor in the terminal cell count is not paid per step. -/
theorem physical (J k K L d p q:ℝ) (hJ:0<J) (hk:0≤k) (hK:0<K) (hL:0≤L)
    (hd:0<d) (hp:0<p) (hq:0<q) (hcost:log (3*K)≤J*d/2) :
    ∃ c:ℝ,0<c ∧ ∃ A:ℝ,0≤A ∧ ∀ M:ℝ,1≤M → ∀ (N:ℕ) (C:ℝ),log M≤J*((N:ℝ)+1) →
      C≤L*M^k → exp (-p*N)+exp (-q*N)+C*((3*K)^N*exp (-((N:ℝ)*J*(k+d))))≤A*M^(-c) := by
  let c:=min (p/J) (min (q/J) (d/2))
  have hc:0<c:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let A:=exp (J*c)*(2+L*exp (J*k))
  refine ⟨c,hc,A,by dsimp [A];positivity,?_⟩
  intro M hM N C hN hC
  have hm:0<M:=zero_lt_one.trans_le hM
  let U:=exp (-((N:ℝ)*J*c))
  have small (r:ℝ) (hr:c≤r/J):exp (-r*N)≤U:=by
    apply exp_le_exp.mpr
    have he:=(le_div_iff₀ hJ).mp hr
    nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg N)]
  have one:=small p (min_le_left ..)
  have two:=small q ((min_le_right ..).trans (min_le_left ..))
  have hc':c≤d/2:=(min_le_right ..).trans (min_le_right ..)
  have hex:M^k≤exp (J*k)*exp ((N:ℝ)*J*k) := by
    rw [Real.rpow_def_of_pos hm,←exp_add];apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hN hk]
  have hbase := HistoryCounting.log_scale_absorbs_count N (B:=K) (by positivity) hcost
  have hs:(3*K)^N*exp (-(N:ℝ)*J*d)≤U :=hbase.trans (exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hc' (mul_nonneg (Nat.cast_nonneg N) hJ.le)]))
  have h₃:C*((3*K)^N*exp (-((N:ℝ)*J*(k+d))))≤L*exp (J*k)*U := by
    calc
      _ ≤ (L*(exp (J*k)*exp ((N:ℝ)*J*k)))*((3*K)^N*exp (-((N:ℝ)*J*(k+d)))) :=
        mul_le_mul_of_nonneg_right (hC.trans (mul_le_mul_of_nonneg_left hex hL)) (by positivity)
      _ = (L*exp (J*k)) * ((3*K)^N * (exp ((N:ℝ)*J*k)*exp (-((N:ℝ)*J*(k+d))))) := by ring
      _ = (L*exp (J*k))*((3*K)^N*exp (-(N:ℝ)*J*d)) := by rw [←exp_add];congr 3;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hu:U≤exp (J*c)*M^(-c):=by simpa only [U,neg_mul] using HistoryCounting.residual_time_power N hm hc.le hN
  calc
    _ ≤ U+U+L*exp (J*k)*U:=add_le_add (add_le_add one two) h₃
    _ = (2+L*exp (J*k))*U:=by ring
    _ ≤ (2+L*exp (J*k))*(exp (J*c)*M^(-c)):=mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _:=by dsimp [A];ring
#print axioms step
#print axioms physical
end ConditionalPowers.FewHistoryPower
