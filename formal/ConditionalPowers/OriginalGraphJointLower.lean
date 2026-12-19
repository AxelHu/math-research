import ConditionalPowers.OriginalGraphRationalProfile
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric ProbabilityTheory Set Filter Real
open scoped ENNReal ProbabilityTheory Topology
namespace ConditionalPowers.OriginalGraphJointLower
open FibreMeasure
variable {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [HasBesicovitchCovering (X×Y)]
/-- For any finite base and measurable Markov family of exact-dimensional vertical laws of positive dimension, the actual joint conditional measure has lower local dimension at least the sum, even when the kernels vary only measurably. -/
theorem from_profile (μ:Measure X) [IsFiniteMeasure μ] (K:Kernel X Y) [IsMarkovKernel K] {d b:ℝ} (posb:0<b)
    (base:exactLocal μ d) (vertical:∀ q:ℚ,0≤(q:ℝ) → (q:ℝ)<b → ∀ᵐ x ∂μ,∀ᵐ y ∂K x,OriginalGraphRationalProfile.Good (K x) y q):
    ∀ᵐ z ∂μ ⊗ₘ K,∀ c<d+b,∀ᶠ r:ℝ in 𝓝[>] 0,c<localSlope (μ ⊗ₘ K) z r:=by
  classical
  let σ:=μ ⊗ₘ K
  have fst:Measure.QuasiMeasurePreserving Prod.fst σ μ:=⟨measurable_fst,by change σ.fst≪μ;rw [show σ.fst=μ from Measure.fst_compProd μ K]⟩
  have old:∀ᵐ z ∂σ,Tendsto (localSlope μ z.1) (𝓝[>] 0) (𝓝 d):=fst.ae base
  have one (α:ℝ) (ha:0≤α) (caps:∀ᵐ x ∂μ,∀ᵐ y ∂K x,OriginalGraphRationalProfile.Good (K x) y α):∀ᵐ z ∂σ,∀ c<d+α,∀ᶠ r:ℝ in 𝓝[>] 0,c<localSlope σ z r:=by
    obtain ⟨S,ms,cover,cap⟩:=OriginalGraphRationalProfile.pieces μ K ha caps
    apply RestrictionSlope.ae_lower_slope_of_countable_restrictions σ S ms cover
    intro n
    filter_upwards [ae_restrict_of_ae (s:=S n) old,Measure.support_mem_ae (μ:=σ.restrict (S n))] with z ed supp
    apply RestrictionSlope.lower_from_eventual_power _ supp
    intro c lt
    obtain ⟨u,cu,ud⟩:=exists_between (show c-α<d by linarith)
    have gap:0<α+u-c:=by linarith
    have rid:Tendsto (fun r:ℝ=>r) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
    have small:∀ᶠ r:ℝ in 𝓝[>] 0,3*r<1/((n:ℝ)+1):=by
      have h:Tendsto (fun r:ℝ=>3*r) (𝓝[>] 0) (𝓝 0):=by simpa only [mul_zero] using rid.const_mul 3
      exact h.eventually_lt_const (by positivity)
    have vanish:Tendsto (fun r:ℝ=>(3:ℝ)^α*r^(α+u-c)) (𝓝[>] 0) (𝓝 0):=by
      have v:=rid.rpow_const (.inr gap.le)
      rw [zero_rpow gap.ne'] at v;simpa only [mul_zero] using v.const_mul ((3:ℝ)^α)
    have positive:∀ᶠ r:ℝ in 𝓝[>] 0,0<r:=self_mem_nhdsWithin
    filter_upwards [OriginalGraphPowerPieces.power μ ed ud,small,positive,vanish.eventually_lt_const zero_lt_one] with r hbase hr hp hc
    have bound:=OriginalGraphVerticalBall.bound μ K (S n) (ms n) z.1 z.2 (r:=r) _ (cap n r hp hr)
    rw [ball_prod_same] at bound
    have real':(σ.restrict (S n)).real (ball z r)≤(3*r)^α*r^u:=by
      have rr:=bound.trans (mul_le_mul_right hbase _)
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)] at rr
      have r':=ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r:=((3*r)^α*r^u))) rr
      have nn:0≤(3*r)^α*r^u:=by positivity
      rw [ENNReal.toReal_ofReal nn] at r';exact r'
    apply real'.trans
    calc
      (3*r)^α*r^u=(3:ℝ)^α*(r^(α+u-c)*r^c):=by rw [Real.mul_rpow (by norm_num) hp.le,←Real.rpow_add hp,sub_add_cancel,Real.rpow_add hp,mul_assoc]
      _≤r^c:=by rw [←mul_assoc];exact (mul_le_mul_of_nonneg_right hc.le (rpow_nonneg hp.le _)).trans_eq (one_mul _)
  have rational:∀ᵐ z ∂σ,∀ q:ℚ,0≤(q:ℝ) → (q:ℝ)<b → ∀ c<d+(q:ℝ),∀ᶠ r:ℝ in 𝓝[>] 0,c<localSlope σ z r:=by
    apply ae_all_iff.mpr;intro q
    by_cases h:0≤(q:ℝ) ∧ (q:ℝ)<b
    · exact (one q h.1 (vertical q h.1 h.2)).mono fun _ v _ _=>v
    · exact ae_of_all _ (fun _ hp hq=>False.elim (h ⟨hp,hq⟩))
  filter_upwards [rational] with z hz
  intro c hc
  obtain ⟨q,hq,ql⟩:=exists_rat_btwn (max_lt posb (show c-d<b by linarith))
  exact hz q ((le_max_left _ _).trans hq.le) ql c (by linarith [(le_max_right 0 (c-d)).trans_lt hq])
theorem lower (μ:Measure X) [IsFiniteMeasure μ] (K:Kernel X Y) [IsMarkovKernel K] {d b:ℝ} (posb:0<b)
    (base:exactLocal μ d) (vertical:∀ᵐ x ∂μ,exactLocal (K x) b):
    ∀ᵐ z ∂μ ⊗ₘ K,∀ c<d+b,∀ᶠ r:ℝ in 𝓝[>] 0,c<localSlope (μ ⊗ₘ K) z r:=by
  apply from_profile μ K posb base
  intro q _ hq
  exact vertical.mono (fun x hx=>OriginalGraphRationalProfile.of_exact _ hq hx)
#print axioms from_profile
#print axioms lower
end ConditionalPowers.OriginalGraphJointLower
