import PeakFlat.MultiCollisionBlocks
import PeakFlat.MeshMaxMass

/-! The independent ℓ-fold collision law is exactly a signed array
of the original samples. Coincident actual mesh cells give the
corresponding collision moment bound. -/
noncomputable section
namespace PeakFlat.MultiCollisionLaw
open MeasureTheory Measure Filter Topology Metric Set Module Finset
open PeakFlat.ActualArray PeakFlat.ActualFourierLaw PeakFlat.ConvolutionEntropy
  PeakFlat.MultiCollisionBlocks PeakFlat.NormalizedSimilarityFamily PeakFlat.ScaledSimilarityClosure
  PeakFlat.AffineWindowLaw PeakFlat.EuclideanGrid PeakFlat.LowPassSchwartz PeakFlat.IdentityArrayLaw
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]

def multiDifference (ν : Measure V) (k : ℕ) : Measure (Output k V) := arrayLaw ν (collBlock k)

instance multiDifference_probability (ν : Measure V) [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure (multiDifference ν k) :=
  arrayLaw_probability ν (collBlock k)

def multiFamily {a : ℝ} (ha : a≤1) (k m : ℕ) : Family (V:=V) (I:=Option (Fin k)) a m :=
  fun _=>⟨ContinuousLinearMap.id ℝ V,1,⟨ha,le_rfl⟩,by
    intro v
    rw [ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply,one_mul]⟩

theorem actual_array_is_scaled_multiDifference (ν : Measure V) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : a≤1) (k m : ℕ) :
    arrayLaw ν (array (collBlock k) (multiFamily ha k m)) =
      scaleTranslate (multiDifference (convolutionPower ν m) k) ((Real.sqrt (m:ℝ))⁻¹) 0 := by
  let c := (Real.sqrt (m:ℝ))⁻¹
  letI : IsProbabilityMeasure (convolutionPower ν m) := convolutionPower_probability ν m
  letI : IsFiniteMeasure (scaleTranslate (multiDifference (convolutionPower ν m) k) c 0) :=
    isFiniteMeasure_map _ _
  apply eq_of_normalized_fourier
  intro ξ
  rw [arrayLaw_fourier,fourier_scaleTranslate,Fintype.prod_sigma,multiDifference,arrayLaw_fourier]
  simp only [phase,inner_zero_left,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  have h (j : Fin m) (i : Option (Fin k)) :
      (array (collBlock k) (multiFamily ha k m) ⟨j,i⟩).adjoint ξ =
      (collBlock k i).adjoint (c • ξ) := by
    simp [array,block,multiFamily,c,map_smul]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,fourier_convolutionPower,Finset.prod_pow]
  rfl

theorem same_mesh_multi_collision
    (ν : Measure V) [IsProbabilityMeasure ν] (B : Finset (Addr V))
    (k : ℕ) {r : ℝ} (hr : 0<r) :
    (∑ z∈B,(ν.real (mesh r z))^(k+1))≤
      (multiDifference ν k).real (closedBall (0:Output k V) (2*distConstant V*(k:ℝ)*r)) := by
  classical
  let S (z : Addr V) :=
    (Set.univ : Set (Option (Fin k))).pi (fun _=>mesh r z)
  let μ := Measure.pi (fun _ : Option (Fin k)=>ν)
  let L (x : Option (Fin k)→V) := ∑ i,collBlock k i (x i)
  let U := closedBall (0:Output k V) (2*distConstant V*(k:ℝ)*r)
  have hL : Measurable L := by unfold L; fun_prop
  have hS (z : Addr V) : MeasurableSet (S z) :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _=>mesh_measurable _ _)
  have hD : (B:Set (Addr V)).PairwiseDisjoint S := by
    intro z _ w _ hzw
    change Disjoint (S z) (S w)
    rw [Set.disjoint_left]
    intro x hz hw
    exact disjoint_left.mp (mesh_disjoint hr (mem_univ _) (mem_univ _) hzw)
      (hz none (Set.mem_univ _)) (hw none (Set.mem_univ _))
  have hSub : (⋃ z∈B,S z)⊆L ⁻¹' U := by
    intro x hx
    obtain ⟨z,hzB,hz⟩ := Set.mem_iUnion₂.mp hx
    have hGap (i : Fin k) : ‖x (some i)-x none‖≤2*distConstant V*r := by
      have h₁ := mesh_distance hr z (x (some i)) (hz (some i) (Set.mem_univ _))
      have h₂ := mesh_distance hr z (x none) (hz none (Set.mem_univ _))
      have h := dist_triangle (x (some i)) (corner r z) (x none)
      rw [dist_comm (x (some i)) (corner r z),dist_eq_norm (x (some i)) (x none)] at h
      linarith
    apply mem_closedBall_zero_iff.mpr
    exact (collBlock_ball_of_pair_gaps k x _ hGap).trans_eq (by ring)
  have H : μ (⋃ z∈B,S z)≤(multiDifference ν k) U := by
    change _≤(μ.map L) U
    rw [Measure.map_apply hL measurableSet_closedBall]
    exact measure_mono hSub
  rw [measure_biUnion_finset hD (fun z _=>hS z)] at H
  have hZ (z : Addr V) : μ (S z)=(ν (mesh r z))^(k+1) := by
    change Measure.pi (fun _ : Option (Fin k)=>ν) (Set.univ.pi (fun _=>mesh r z))=_
    rw [Measure.pi_pi]
    simp [Finset.prod_const,Fintype.card_option]
  simp_rw [hZ] at H
  have hFin : (multiDifference ν k) U≠⊤ := measure_ne_top _ _
  have h := ENNReal.toReal_mono hFin H
  rw [ENNReal.toReal_sum (fun z _=>ENNReal.pow_ne_top (measure_ne_top _ _))] at h
  simpa only [ENNReal.toReal_pow,←measureReal_def] using h

#print axioms actual_array_is_scaled_multiDifference
#print axioms same_mesh_multi_collision
end PeakFlat.MultiCollisionLaw
