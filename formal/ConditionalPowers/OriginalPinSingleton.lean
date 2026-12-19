import ConditionalPowers.OriginalOuterScales
import Mathlib.Tactic
noncomputable section
open Set Filter Real MeasureTheory
open scoped ENNReal Topology
namespace ConditionalPowers.OriginalPinSingleton
open CylinderGain BandLimit
/-- Single-scale pin selection on the genuine (possibly unnormalised)
parameter law. No artificial Euclidean encoding or parameter-cell
multiplicity is used. A single rational u works for almost all pins. -/
theorem select {X:Type*} [MeasurableSpace X] (μ:Measure X) (cost:ℕ→ℚ→X→ℝ≥0∞)
    (meas:∀ (n:ℕ) (u:ℚ),0<(u:ℝ) → (u:ℝ)<1/2 → AEMeasurable (cost n u) μ)
    (δ r D c₁ M₀:ℝ) (hδ:0<δ) (hr:0<r) (hc₁:0<c₁)
    (H E:ℝ≥0∞) (hH:H<∞) (hE:E<∞)
    (mean:∀ (n:ℕ) (u:ℚ),0<(u:ℝ) → (u:ℝ)<1/2 → M₀≤((2:ℝ)^n)^((u:ℝ)/2) → exp (-(time n u))*D<r →
      let A:ℝ:=2^n
      (∫⁻ x,cost n u x ∂μ)≤H*ENNReal.ofReal ((A^((u:ℝ)/2))^(-c₁))+E*ENNReal.ofReal (A^(-(1-2*(u:ℝ))))):
    ∃ (c:ℝ) (u:ℚ),0<c ∧ 0<(u:ℝ) ∧ (u:ℝ)<1/2 ∧ (u:ℝ)<δ ∧
      ∀ᵐ x ∂μ,∀ᶠ n:ℕ in atTop,cost n u x≤((2:ℝ≥0∞)^n)^(-c):=by
  obtain ⟨u,hu,lim⟩:=exists_rat_btwn (lt_min hδ (by norm_num:0<(1:ℝ)/2))
  have h₁:(u:ℝ)<1/2:=lim.trans_le (min_le_right ..)
  have hδ':(u:ℝ)<δ:=lim.trans_le (min_le_left ..)
  obtain ⟨c,hc,rate⟩:=OriginalStopScale.budget (fun _:Fin 1=>(u:ℝ)) (fun _=>⟨hu,h₁⟩) 1 1 c₁ zero_lt_one zero_lt_one hc₁
  let A:=fun n:ℕ=>(2:ℝ)^n
  have top:Tendsto A atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have one:0<1-(u:ℝ):=by linarith
  have lim₁:Tendsto (fun n:ℕ=>(A n)^(-(1-(u:ℝ)))) atTop (𝓝 0):=(tendsto_rpow_neg_atTop one).comp top
  have lim₂:Tendsto (fun n:ℕ=>(A n)^(-(1-(u:ℝ)))*D) atTop (𝓝 0):=by simpa only [zero_mul] using lim₁.mul_const D
  have small:∀ᶠ n:ℕ in atTop,exp (-(time n u))*D<r:=by
    apply (lim₂.eventually_lt_const hr).mono;intro n hn
    have eq:exp (-(time n u))=(A n)^(-(1-(u:ℝ))):=by
      rw [Real.rpow_def_of_pos (show 0<A n by dsimp [A];positivity)]
      congr 1;dsimp only [A,time];rw [log_pow];ring
    rwa [eq]
  have late:∀ᶠ n:ℕ in atTop,M₀≤(A n)^((u:ℝ)/2):=((tendsto_rpow_atTop (half_pos hu)).comp top).eventually (eventually_ge_atTop M₀)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (late.and small)
  let f:=fun (n:ℕ) (x:X)=>if N≤n then cost n u x else 0
  have mf n:AEMeasurable (f n) μ:=by by_cases h:N≤n <;> simp only [f,h,if_true,if_false];exact meas n u hu h₁;exact aemeasurable_const
  have em n:(∫⁻ x,f n x ∂μ)≤(H+E)*(decay c)^n:=by
    by_cases h:N≤n
    · simp only [f,if_pos h];rw [←band_decay_power]
      have big:ENNReal.ofReal ((A n)^(-c))=((2:ℝ≥0∞)^n)^(-c):=by
        rw [←ENNReal.ofReal_rpow_of_pos (show 0<A n by dsimp [A];positivity)]
        change (ENNReal.ofReal ((2:ℝ)^n))^(-c)=_;rw [ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ))];norm_num
      rw [←big,add_mul]
      have q:=(rate (A n) (one_le_pow₀ (by norm_num))).2 0
      exact (mean n u hu h₁ (hN n h).1 (hN n h).2).trans (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal q.1) _) (mul_le_mul_right (ENNReal.ofReal_le_ofReal q.2) _))
    · simp [f,h]
  have hab:decay c<decay (c/2):=ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) (by linarith)
  have ae:=LocalCriterion.ae_geometric_of_integral μ f (ENNReal.add_ne_top.mpr ⟨hH.ne,hE.ne⟩) hab (decay_lt_one (half_pos hc)) mf em
  refine ⟨c/2,u,half_pos hc,hu,h₁,hδ',?_⟩
  apply ae.mono;intro x hx;filter_upwards [hx,eventually_ge_atTop N] with n hn h
  rw [band_decay_power];simpa only [f,if_pos h] using hn.le
#print axioms select
end ConditionalPowers.OriginalPinSingleton
