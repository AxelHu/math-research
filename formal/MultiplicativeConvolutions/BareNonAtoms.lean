import MultiplicativeConvolutions.BareAffineSystem
import MultiplicativeConvolutions.OriginalSourceSupport
import MultiplicativeConvolutions.SourceClockBounds

/-! A nonpoint real affine Bernoulli code has no atoms, including at a prescribed chart denominator. Use the proved power sublevel estimate for the original law, not an assumption of exact dimensionality. -/
noncomputable section
namespace MultiplicativeConvolutions.BareNonAtoms
open Set Filter MeasureTheory Topology
open MultiplicativeConvolutions.OriginalSourceSupport MultiplicativeConvolutions.SourceClockBounds
open MultiplicativeConvolutions.GlobalAnalyticSublevel MultiplicativeConvolutions.BareAffineSystem
variable {m : ℕ} [NeZero m]
theorem nonatomic (b s : Fin m→ℝ) (hs : ∀ j,0 < |s j| ∧ |s j|<1)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (hp : ∀ j,0<μ {j})
    (hn : (rawLaw (invariantCode b s hs) μ).support.Nontrivial) (c : ℝ) :
    rawLaw (invariantCode b s hs) μ {c}=0:=by
  classical
  let C:=invariantCode b s hs
  let ν:=rawLaw C μ
  let P:=Measure.pi (fun _ : Fin 1=>ν)
  let f (x : Fin 1→ℝ):=x 0-c
  obtain ⟨a,B,ha,hB,hmin,hmax⟩:=bounds (fun _ : Fin 1=>s) (fun _=>hs)
  obtain ⟨α,K,r,hα,_hK,hr,hsub⟩:=global_analytic_sublevel (fun _ : Fin 1=>interval b s) (fun _=>C) (fun _=>μ)
    (fun _=>centered_infinite_of_original C μ b s (map_formula b s hs) hp hs hn)
    (fun _=>b) (fun _=>s) (fun _=>map_formula b s hs) (fun _ j=>(hs j).1) ha hmin hB hmax
    f (fun x _=>((ContinuousLinearMap.proj 0 : (Fin 1→ℝ)→L[ℝ]ℝ).analyticAt x).sub analyticAt_const)
    ⟨fun _=>c+1,by simp [f]⟩
  have hr0 : Tendsto (fun n : ℕ=>Real.exp (-(n:ℝ))) atTop (𝓝 0):=Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hK0 : Tendsto (fun n : ℕ=>K*Real.exp (-(n:ℝ))^α) atTop (𝓝 0):=by
    have ht:=(Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hα)).const_mul K
    simpa only [←Real.exp_mul,neg_mul,mul_zero] using ht
  have hmeas : P.real {x | x 0=c}≤0:=by
    apply ge_of_tendsto hK0
    filter_upwards [hr0.eventually_lt_const hr] with n hr'
    refine (measureReal_mono (s₂:={x| |f x|≤Real.exp (-(n:ℝ))}) ?_ (measure_ne_top P _)).trans (hsub _ (Real.exp_pos _) hr')
    intro x hx
    change x 0=c at hx
    change |f x|≤Real.exp (-(n:ℝ))
    simpa only [f,hx,sub_self,abs_zero] using (Real.exp_pos (-(n:ℝ))).le
  have hz : P {x | x 0=c}=0:=((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hmeas ENNReal.toReal_nonneg)).resolve_right (measure_ne_top P _)
  have hpres:=(measurePreserving_eval (fun _ : Fin 1=>ν) 0).map_eq
  change ν {c}=0
  rw [←hpres,Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
  exact hz
end MultiplicativeConvolutions.BareNonAtoms
