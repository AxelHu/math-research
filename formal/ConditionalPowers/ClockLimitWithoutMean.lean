import ConditionalPowers.ClockLimit
import Mathlib.Tactic

/-! A compact Cesàro family can be pinned to its first harmonic cluster
point using the semigroup's mixed-average identity, without already
knowing a stationary law. This does not identify the limiting constant
as an integral against a particular Haar state measure. -/
noncomputable section
namespace ConditionalPowers.ClockLimitWithoutMean
open MeasureTheory BoundedContinuousFunction Set Filter Topology Metric
open ConditionalPowers
open ConditionalPowers.ClockLimit
open scoped NNReal

variable {S T U : Type*} [MetricSpace S] [CompactSpace S] [Nonempty S]
variable [MeasurableSpace S] [BorelSpace S]

theorem limit_from_mixed_averages
    (K : T→S→Measure S) [∀ t x,IsProbabilityMeasure (K t x)]
    (reach : ∀ x,Dense (⋃ t,(K t x).support))
    (B : U→(S→ᵇℝ)) (l : Filter U) [NeBot l]
    (A : U→(S→ᵇℝ)→(S→ᵇℝ))
    (hCompact : IsCompact (closure (Set.range B)))
    (hAsym : ∀ t x,Tendsto (fun u=>(∫ y,B u y ∂K t x)-B u x) l (𝓝 0))
    (hNonexp : ∀ u,LipschitzWith 1 (A u))
    (hConst : ∀ u c,A u (BoundedContinuousFunction.const S c)=BoundedContinuousFunction.const S c)
    (hMixed : ∀ v,Tendsto (fun u=>dist (B u) (A u (B v))) l (𝓝 0)) :
    ∃ c : ℝ,Tendsto B l (𝓝 (BoundedContinuousFunction.const S c)) := by
  have hMap : Filter.map B l ≤ 𝓟 (closure (Set.range B)) := by
    rw [Filter.map_le_iff_le_comap,Filter.comap_principal,Filter.le_principal_iff]
    exact Eventually.of_forall fun v=>subset_closure (mem_range_self v)
  obtain ⟨f,_,hf⟩ := hCompact.exists_mapClusterPt hMap
  have hEq (t : T) (x : S) : (∫ y,f y ∂K t x)=f x := by
    let L (g : S→ᵇℝ) := (∫ y,g y ∂K t x)-g x
    have hL : Continuous L := (integral_bcf_lipschitz (K t x)).continuous.sub (continuous_eval_const x)
    have hQ : MapClusterPt (L f) l (L ∘ B) := hf.continuousAt_comp hL.continuousAt
    have h0 : L f=0 := eq_of_nhds_neBot ((hQ.clusterPt.mono (hAsym t x)).neBot)
    exact sub_eq_zero.mp h0
  obtain ⟨c,rfl⟩ := markov_harmonic_constant K reach f hEq
  let C := BoundedContinuousFunction.const S c
  refine ⟨c,Metric.tendsto_nhds.mpr (fun ε hε=>?_ )⟩
  have hHalf : 0<ε/2 := half_pos hε
  have hNear : ∃ᶠ v in l,dist (B v) C<ε/2 :=
    hf.frequently (show ∀ᶠ x in 𝓝 C,x∈Metric.ball C (ε/2) from ball_mem_nhds C hHalf)
  obtain ⟨v,hv⟩ := hNear.exists
  filter_upwards [(hMixed v).eventually_lt_const hHalf] with u hu
  have hCon := (hNonexp u).dist_le_mul (B v) C
  rw [show A u C=C from hConst u c,NNReal.coe_one,one_mul] at hCon
  have hTri := dist_triangle (B u) (A u (B v)) C
  linarith only [hTri,hCon,hu,hv]

#print axioms limit_from_mixed_averages
end ConditionalPowers.ClockLimitWithoutMean
