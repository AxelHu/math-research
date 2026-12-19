import PeakFlat.FamilyCentralEnvelope
import PeakFlat.UniversalGaussianBarrier
import Mathlib.Tactic

/-! A common polynomial barrier radius and constants for all concrete
arrays, including their true first-prefix transition kernels. -/
noncomputable section
namespace PeakFlat.FamilySpatialBounds
open MeasureTheory Measure Set Metric Module
open ActualArray ActualArrayTail ScaledSimilarityClosure ActualStoppedIteration
open NormalizedSimilarityFamily NormalizedFamilyEnergy FamilyCentralEnvelope
open FiniteShiftKernel PolynomialBarrierTails UniversalGaussianBarrier
open scoped RealInnerProductSpace ENNReal NNReal

variable {V W I : Type*} [Fintype I] [Nonempty I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W] [CompleteSpace W]
  [MeasurableSpace W] [BorelSpace W]

def vectorRate (W : Type*) [AddCommGroup W] [Module ℝ W] (Q : ℝ≥0) : ℝ :=
  (2*((Q:ℝ)*(finrank ℝ W:ℝ))^2)⁻¹

omit [CompleteSpace W] [MeasurableSpace W] [BorelSpace W] in
theorem vectorRate_pos (Q : ℝ≥0) (hQ : 0<Q) : 0<vectorRate W Q := by
  have hd : 0<(finrank ℝ W:ℝ) := Nat.cast_pos.mpr finrank_pos
  have hQ' : 0<(Q:ℝ) := NNReal.coe_pos.mpr hQ
  unfold vectorRate
  positivity

omit [CompleteSpace W] [BorelSpace W] in
theorem vectorTail_to_GaussianTail {μ : Measure W} {Q : ℝ≥0} (hQ : 0<Q)
    (H : ∀ s,0≤s → μ.real {z : W | s≤‖z‖}≤
      2*(finrank ℝ W:ℝ)*Real.exp (-(s/(finrank ℝ W:ℝ))^2/(2*(Q:ℝ)^2))) :
    GaussianTail μ (2*(finrank ℝ W:ℝ)) (vectorRate W Q) := by
  intro s hs
  have hd : 0<(finrank ℝ W:ℝ) := Nat.cast_pos.mpr finrank_pos
  have hQ' : 0<(Q:ℝ) := NNReal.coe_pos.mpr hQ
  refine (H s hs).trans_eq ?_
  congr 2
  unfold vectorRate
  field_simp [hd.ne',hQ'.ne']

theorem uniform_family_spatial_bounds {M : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hA : ∀ j,adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    {a β ρ : ℝ} (ha : 0<a) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β) (hρ : 0<ρ) (hρ₁ : ρ≤1)
    (B : I→V→L[ℝ] W) (hB : ∀ y≠0,∃ i,(B i).adjoint y≠0)
    (Q : ℝ≥0) (hQ : 0<Q) (hSupp : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ))
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (k : ℕ) (hsmall : (ρ^finrank ℝ W)⁻¹*(4*ρ)^k≤1/8) :
    ∃ R≥1,∃ C>0,∃ U>0,∀ n : ℕ,∃ N : ℕ,
      ∃ K : ∀ X : Family (V:=V) (I:=I) a (n+1),
        (∀ i,choices p A w r (array B) (fun X i=>(X i).scale) N ρ X i)→Family (V:=V) (I:=I) a (n+1),
      (∀ X f i,array B (K X f) i=prefixChild p A w r (array B) (fun X i=>(X i).scale) N ρ X f i) ∧
      ∀ (X : Family (V:=V) (I:=I) a (n+1)) y,
        ((arrayLaw ν (array B X)).real (closedBall y 1)≤U*weight k y) ∧
        (prefixKernel p A w r (array B) (fun X i=>(X i).scale) N ρ K
          (fun z=>weight k z.2) (X,y)≤C*weight k y) ∧
        (R<‖y‖ → prefixKernel p A w r (array B) (fun X i=>(X i).scale) N ρ K
          (fun z=>weight k z.2) (X,y)≤weight k y/4) := by
  obtain ⟨D,hD,E₁,hE₁,E₂,hE₂,hFamily⟩ := family_uniform_energy B ha hB
  let D' : ℝ≥0 := (D*Real.sqrt (Fintype.card I)).toNNReal
  have hDreal : (D':ℝ)=D*Real.sqrt (Fintype.card I) := Real.coe_toNNReal _ (by positivity)
  have hD' : 0<D' := NNReal.coe_pos.mp (by rw [hDreal]; positivity)
  let S₀ := 1+∑ j,‖w j‖
  have hS₀ : 0<S₀ := by dsimp only [S₀]; positivity
  let S : ℝ≥0 := (S₀/(1-β)).toNNReal
  have hSreal : (S:ℝ)=S₀/(1-β) := Real.coe_toNNReal _ (div_nonneg hS₀.le (sub_nonneg.mpr hβ₁.le))
  have hS : 0<S := NNReal.coe_pos.mp (by rw [hSreal]; exact div_pos hS₀ (sub_pos.mpr hβ₁))
  have hW (j : Fin M) : ‖w j‖ ≤ (1-β)*(S:ℝ) := by
    rw [hSreal,mul_comm (1-β),div_mul_cancel₀ _ (sub_pos.mpr hβ₁).ne']
    exact (Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hOp (n : ℕ) (X : Family (V:=V) (I:=I) a (n+1)) (i : index (I:=I) (n+1)) :
      ‖array B X i‖≤(D':ℝ)/Real.sqrt (Fintype.card (index (I:=I) (n+1)):ℝ) := by
    rw [hDreal,div_sqrt_card_index]
    exact (hFamily _ (Nat.succ_pos n) X).1 i
  have hdR : 0≤2*(finrank ℝ W:ℝ) := by positivity
  obtain ⟨R,hR,C,hC,hTail⟩ := universal_shift_barrier (W:=W) k (finrank ℝ W) hρ hdR
    (vectorRate_pos (W:=W) (S*D') (mul_pos hS hD')) hsmall
  obtain ⟨U,hU,hUnit⟩ := universal_initial_ball (W:=W) k hdR
    (vectorRate_pos (W:=W) (Q*D') (mul_pos hQ hD'))
  refine ⟨R,hR,C,hC,U,hU,fun n=>?_⟩
  obtain ⟨N,K,hK⟩ := family_prefix_stable p A w r hA ha hβ hβ₁ hLo hHi hρ hρ₁ B (n+1)
  let initial := fun (X : Family (V:=V) (I:=I) a (n+1)) i=>(X i).scale
  have hWeights := prefixP_sum p A w r (array B) initial N ρ ν hν
  refine ⟨N,K,hK,fun X y=>?_⟩
  have H₁ : GaussianTail (arrayLaw ν (array B X)) (2*(finrank ℝ W:ℝ)) (vectorRate W (Q*D')) :=
    vectorTail_to_GaussianTail (mul_pos hQ hD') (fun _ hs=>
      actual_array_tail ν Q D' hSupp hCenter (array B X) (hOp n X) hs)
  let μ := prefixShift p A w r (array B) initial N ρ X
  have hAN (j : Fin M) : ‖A j‖≤β := by
    rw [←ContinuousLinearMap.adjoint.norm_map (A j)]
    apply ContinuousLinearMap.opNorm_le_bound _ hβ
    intro x
    rw [hA j x]
    exact mul_le_mul_of_nonneg_right (hHi j) (norm_nonneg x)
  have hμ : GaussianTail μ (2*(finrank ℝ W:ℝ)) (vectorRate W (S*D')) :=
    vectorTail_to_GaussianTail (mul_pos hS hD') (fun _ hs=>
      actual_prefix_shift_gaussian p A w r (array B) initial N ρ ν hp hν hSupp hCenter S D' hAN hW (hOp n) X hs)
  letI (X : Family (V:=V) (I:=I) a (n+1)) (i : index (I:=I) (n+1)) :
      IsProbabilityMeasure (StoppedShiftLaw.indexLaw (prefixP p A w r (array B) initial N ρ X i)) :=
    StoppedShiftLaw.indexLaw_probability _ (hWeights X i)
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  refine ⟨hUnit _ H₁ y,?_ ⟩
  rw [kernel_of_spatial_function _ hWeights K _ _ _ _ (weight_continuous k).measurable]
  exact hTail _ hμ y

#print axioms uniform_family_spatial_bounds
end PeakFlat.FamilySpatialBounds
