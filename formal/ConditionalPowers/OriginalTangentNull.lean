import ConditionalPowers.OriginalRegularCones
import ConditionalPowers.OriginalPulledCone
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
noncomputable section
open Set Metric Real MeasureTheory Filter Topology Function
open scoped ENNReal
namespace ConditionalPowers.OriginalTangentNull
open OriginalPulledCone
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Every sufficiently fine genuine stopped mixture is a convex average of these bounded pullbacks; an upper bound uniform over its realized frames is an upper bound for the original measure. -/
def Fine (μ:Measure X) (R H:ℝ):Prop:=
  ∀ τ>0,∃ a:ℝ,0<a ∧ a<τ ∧ ∀ K:Set X,IsCompact K→∀ b:ℝ≥0∞,
    (∀ (v:X) (C:X→L[ℝ]X),‖C‖≤1→Surjective C→(∀ x,‖x‖≤H*‖C x‖)→
       μ ((affine v a C ⁻¹' K)∩closedBall 0 R)≤b)→ μ K≤b
theorem compact {μ:Measure X} {R H:ℝ} (hr:0<R) (hp:0<H) (fine:Fine μ R H)
    (slabs:PinSlab.HasSlabs μ) {K:Set X} (cp:IsCompact K) {f:X→Y} (zero:∀ x∈K,f x=0)
    (reg:∀ x∈K,∃ D:X→L[ℝ]Y,HasStrictFDerivAt f D x ∧ D≠0) :μ K=0:=by
  obtain ⟨S,α,_,hα,caps⟩:=slabs
  have estimate (r:ℝ) (pos:0<r) (small:r≤1):μ K≤ENNReal.ofReal (S*r^α):=by
    let ε:=r/(2*R*H)
    have he:0<ε:=by dsimp [ε];positivity
    have eq:ε*(2*R)*H=r:=by dsimp [ε];field_simp
    obtain ⟨δ,hδ,thin⟩:=OriginalRegularCones.compact cp zero reg he
    obtain ⟨a,ha,sa,h⟩:=fine (δ/(2*R)) (by positivity)
    apply h K cp
    intro v C nC onto lower
    by_cases live:((affine v a C ⁻¹' K)∩closedBall 0 R).Nonempty
    · obtain ⟨P,nP,c,sub⟩:=cylinder hp he hr ha ((lt_div_iff₀ (by positivity : 0<2*R)).mp sa) thin v C nC onto lower live
      rw [eq] at sub
      exact (measure_mono sub).trans (caps P nP c r pos small)
    · rw [not_nonempty_iff_eq_empty.mp live,measure_empty];exact zero_le _
  have lim:Tendsto (fun r:ℝ=>ENNReal.ofReal (S*r^α)) (𝓝[>] 0) (𝓝 0):=by
    have hc:Continuous (fun r:ℝ=>ENNReal.ofReal (S*r^α)):=ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hα.le))
    simpa [Real.zero_rpow hα.ne'] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply le_antisymm _ (zero_le _)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with r hr h1
  exact estimate r hr h1.le
#print axioms compact
end ConditionalPowers.OriginalTangentNull
