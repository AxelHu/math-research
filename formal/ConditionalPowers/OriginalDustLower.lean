import ConditionalPowers.OriginalDustBlocks
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology MeasureTheory Metric Real
open scoped ENNReal
namespace ConditionalPowers.OriginalDustLower
open OriginalDustWords OriginalDustSource OriginalDustBlocks
/-- The upper local dimension never exceeds one on the whole carrier, without any projection theorem: at depth n a complete original four-letter cylinder fits into the ball of radius 3·4^{-n}. -/
theorem lower {t:ℝ} (ht:0≤t) (hl:t≤2) {x:ℝ} (hx:x∈K t) {r:ℝ} (hr:0<r) (small:r≤1):
    r/12≤(law t).real (ball x r):=by
  obtain ⟨z,rfl⟩:=hx
  obtain ⟨n,lo,hi⟩:=exists_nat_pow_near_of_lt_one (by positivity:0<r/3) (by linarith:r/3≤1) (by norm_num:0<(1/4:ℝ)) (by norm_num:(1/4:ℝ)<1)
  let j:=n+1
  have nz:0<(4:ℝ)^j:=by positivity
  have lt:3*(((4:ℝ)^j)⁻¹)<r:=by
    have e:((4:ℝ)^j)⁻¹=(1/4:ℝ)^(n+1):=by simp [j,one_div]
    rw [e];linarith
  have sub:cell (wordAt j z)⊆πₜ t ⁻¹' ball (πₜ t z) r:=by
    intro y hy
    have ey:=physical t y j;have ez:=physical t z j
    rw [show wordAt j y=wordAt j z from hy] at ey
    have b:=bounds ht (fun i=>y (j+i));have c:=bounds ht (fun i=>z (j+i))
    have hd:(4:ℝ)^j*(πₜ t y-πₜ t z)=πₜ t (fun i=>y (j+i))-πₜ t (fun i=>z (j+i)):=by linarith
    have top:|(4:ℝ)^j*(πₜ t y-πₜ t z)|≤3:=by rw [hd];apply abs_le.mpr;constructor <;>linarith
    rw [abs_mul,abs_of_pos nz] at top
    have b':|πₜ t y-πₜ t z|≤3/4^j:=(le_div_iff₀ nz).mpr (by linarith [mul_comm (4^j:ℝ) |πₜ t y-πₜ t z|])
    exact mem_ball.mpr (b'.trans_lt (by simpa only [div_eq_mul_inv] using lt))
  have low:ω.real (cell (wordAt j z))≤(law t).real (ball (πₜ t z) r):=by
    simp only [Measure.real,law,Measure.map_apply (cont t).measurable measurableSet_ball];exact ENNReal.toReal_mono (measure_ne_top ω _) (measure_mono sub)
  rw [Measure.real,mass,ENNReal.toReal_pow,ENNReal.toReal_inv] at low
  norm_num only [ENNReal.toReal_ofNat] at low
  have e:(1/4:ℝ)^j=(1/4:ℝ)^n*(1/4):=by simp [j,pow_succ,one_div]
  rw [e] at low;linarith
#print axioms lower
end ConditionalPowers.OriginalDustLower
