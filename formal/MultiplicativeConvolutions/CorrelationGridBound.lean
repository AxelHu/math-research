import MultiplicativeConvolutions.ShannonCollision
import MultiplicativeConvolutions.ExactCellDecay
/-! The grid collision probability is bounded by the small-distance probability of two independent copies. -/
noncomputable section
namespace MultiplicativeConvolutions.CorrelationGridBound
open Set MeasureTheory Filter Topology Metric
open MultiplicativeConvolutions.ShannonCollision MultiplicativeConvolutions.ExactCellDecay
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.IntegerGridMarginal
open scoped ENNReal Classical
variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
theorem equal_labels (μ : Measure X) [IsProbabilityMeasure μ] (f : X→A) (hf : Measurable f) :
    (μ.prod μ).real {z:X×X | f z.1=f z.2}=collision (obsWeight μ f):=by
  let B (i : A):=f ⁻¹' {i}
  let T (i : A):=B i ×ˢ B i
  have hB (i) : MeasurableSet (B i):=hf (measurableSet_singleton i)
  have hT (i) : MeasurableSet (T i):=(hB i).prod (hB i)
  have hu : {z:X×X | f z.1=f z.2}=⋃ i∈(Finset.univ:Finset A),T i:=by
    ext z
    constructor
    · intro h
      exact mem_iUnion₂.mpr ⟨f z.1,Finset.mem_univ _,rfl,Eq.symm h⟩
    · rintro h
      obtain ⟨i,_,h1,h2⟩:=mem_iUnion₂.mp h
      exact h1.trans h2.symm
  have hp : (↑(Finset.univ:Finset A):Set A).PairwiseDisjoint T:=by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (hi.1.symm.trans hj.1)
  rw [Measure.real,hu,measure_biUnion_finset hp (fun i _=>hT i),ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro i _
  change ((μ.prod μ) (B i ×ˢ B i)).toReal=_
  rw [Measure.prod_prod,ENNReal.toReal_mul]
  rfl
def closeMass (μ : Measure ℝ) (t : ℝ):=(μ.prod μ).real {z : ℝ×ℝ | |z.1-z.2|≤Real.exp (-t)}
theorem collision_le_close (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) (t : ℝ) :
    collision (obsWeight μ (scalarGrid B t))≤closeMass μ t:=by
  let f:=scalarGrid B t
  have hm : Measurable f:=(measurable_of_countable (clipCoordinate _)).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  rw [←equal_labels μ f hm]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae hB,(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae hB] with z h1 h2 he
  have H:=congrArg Subtype.val (show scalarGrid B t z.1=scalarGrid B t z.2 from he)
  rw [scalarGrid_value B t h1,scalarGrid_value B t h2] at H
  have h:=Int.abs_sub_lt_one_of_floor_eq_floor H
  rw [←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm] at h
  change |z.1-z.2|≤Real.exp (-t)
  rw [Real.exp_neg,←one_div]
  exact ((lt_div_iff₀ (Real.exp_pos _)).mpr h).le
theorem comparison (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) (t : ℝ) :
    -Real.log (closeMass μ t) ≤ integerEntropy μ t:=by
  let f:=scalarGrid B t
  have hm : Measurable f:=(measurable_of_countable (clipCoordinate _)).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have hp (i) : 0≤obsWeight μ f i:=ENNReal.toReal_nonneg
  have hmass:=obsWeight_sum μ f hm
  rw [true_marginal_grid μ B hB t]
  exact (neg_le_neg (Real.log_le_log (collision_pos _ hp hmass) (collision_le_close μ B hB t))).trans (collision_entropy_le _ hp hmass)
end MultiplicativeConvolutions.CorrelationGridBound
