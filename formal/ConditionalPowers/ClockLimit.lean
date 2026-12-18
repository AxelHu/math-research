import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Compactness and the maximum principle in the clock-state
equilibrium proof. The Markov laws need not be Feller individually:
only the time-averaged functions are assumed equicontinuous. -/
noncomputable section
namespace ConditionalPowers.ClockLimit
open MeasureTheory BoundedContinuousFunction Set Filter Topology

variable {S T U : Type*} [MetricSpace S] [CompactSpace S] [Nonempty S]
  [MeasurableSpace S] [BorelSpace S]

omit [CompactSpace S] [Nonempty S] in
theorem integral_bcf_lipschitz (m : Measure S) [IsProbabilityMeasure m] :
    LipschitzWith 1 (fun f : S→ᵇℝ=>∫ x,f x ∂m) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  rw [← integral_sub (f.integrable (μ:=m)) (g.integrable (μ:=m))]
  have H := norm_integral_le_of_norm_le_const (μ:=m)
    (f:=fun x=>(f-g) x) (C:=‖f-g‖) (ae_of_all _ (fun x=>(f-g).norm_coe_le_norm x))
  simpa only [BoundedContinuousFunction.sub_apply,probReal_univ,mul_one] using H

theorem markov_harmonic_constant (K : T→S→Measure S)
    [∀ t x,IsProbabilityMeasure (K t x)]
    (reach : ∀ x, Dense (⋃ t,(K t x).support))
    (f : S→ᵇℝ) (hF : ∀ t x, (∫ y,f y ∂K t x)=f x) :
    ∃ a, f=BoundedContinuousFunction.const S a := by
  obtain ⟨x₀,_,hMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  let a := f x₀
  let Z := {x : S | f x=a}
  have hZ : IsClosed Z := isClosed_eq f.continuous continuous_const
  have hSupp (t : T) : (K t x₀).support⊆Z := by
    let m := K t x₀
    letI : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (K t x₀))
    have hi : Integrable (fun x=>a-f x) m := (integrable_const a).sub (f.integrable (μ:=m))
    have hPos : ∀ x,0≤a-f x := fun x=>sub_nonneg.mpr (hMax (Set.mem_univ x))
    have hMean : (∫ x,a-f x ∂m)=0 := by
      rw [integral_sub (integrable_const (μ:=m) a) (f.integrable (μ:=m)),integral_const,probReal_univ,one_smul,
        hF t x₀,sub_self]
    have hZero := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hPos) hi).mp hMean
    have hSet : ∀ᵐ x ∂m,x∈Z := hZero.mono fun x h=>sub_eq_zero.mp h |>.symm
    exact Measure.support_subset_of_isClosed hZ hSet
  have hAll : closure (⋃ t,(K t x₀).support)⊆Z :=
    closure_minimal (Set.iUnion_subset hSupp) hZ
  refine ⟨a,?_⟩
  ext x
  exact hAll ((reach x₀).closure_eq ▸ Set.mem_univ x)

theorem compact_markov_average
    (σ : Measure S) [IsProbabilityMeasure σ] (K : T→S→Measure S)
    [∀ t x,IsProbabilityMeasure (K t x)]
    (reach : ∀ x, Dense (⋃ t,(K t x).support))
    (B : U→(S→ᵇℝ)) (l : Filter U) (a : ℝ)
    (hCompact : IsCompact (closure (Set.range B)))
    (hMean : Tendsto (fun u=>∫ x,B u x ∂σ) l (𝓝 a))
    (hAsym : ∀ t x,Tendsto (fun u=>(∫ y,B u y ∂K t x)-B u x) l (𝓝 0)) :
    Tendsto B l (𝓝 (BoundedContinuousFunction.const S a)) := by
  apply hCompact.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun u=>subset_closure ⟨u,rfl⟩)
  intro f _ hf
  have hEq (t : T) (x : S) : (∫ y,f y ∂K t x)=f x := by
    let L (g : S→ᵇℝ) := (∫ y,g y ∂K t x)-g x
    have hL : Continuous L := (integral_bcf_lipschitz (K t x)).continuous.sub (continuous_eval_const x)
    have hQ : MapClusterPt (L f) l (L ∘ B) := hf.continuousAt_comp hL.continuousAt
    have h0 : L f=0 := eq_of_nhds_neBot ((hQ.clusterPt.mono (hAsym t x)).neBot)
    exact sub_eq_zero.mp h0
  obtain ⟨c,rfl⟩ := markov_harmonic_constant K reach f hEq
  let L (g : S→ᵇℝ) := ∫ y,g y ∂σ
  have hL : Continuous L := (integral_bcf_lipschitz σ).continuous
  have hQ : MapClusterPt (L (BoundedContinuousFunction.const S c)) l (L ∘ B) :=
    hf.continuousAt_comp hL.continuousAt
  have he : L (BoundedContinuousFunction.const S c)=a :=
    eq_of_nhds_neBot ((hQ.clusterPt.mono hMean).neBot)
  have h : c=a := by simpa [L,integral_const,probReal_univ] using he
  rw [h]

theorem equicontinuous_markov_average
    (σ : Measure S) [IsProbabilityMeasure σ] (K : T→S→Measure S)
    [∀ t x,IsProbabilityMeasure (K t x)]
    (reach : ∀ x, Dense (⋃ t,(K t x).support))
    (B : U→(S→ᵇℝ)) (l : Filter U) (a C : ℝ)
    (hRange : ∀ u x, B u x∈Icc (-C) C)
    (hEqui : Equicontinuous ((↑) : Set.range B→S→ℝ))
    (hMean : Tendsto (fun u=>∫ x,B u x ∂σ) l (𝓝 a))
    (hAsym : ∀ t x,Tendsto (fun u=>(∫ y,B u y ∂K t x)-B u x) l (𝓝 0)) :
    Tendsto B l (𝓝 (BoundedContinuousFunction.const S a)) :=
  compact_markov_average σ K reach B l a
    (BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc (Set.range B)
      (fun _ x ⟨u,hu⟩=>hu ▸ hRange u x) hEqui)
    hMean hAsym

#print axioms markov_harmonic_constant
#print axioms compact_markov_average
#print axioms equicontinuous_markov_average
end ConditionalPowers.ClockLimit
