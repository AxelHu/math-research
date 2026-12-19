import PeakFlat.StoppedShiftBounds
import PeakFlat.ArraySubgaussianTail
import Mathlib.Tactic

/-! The actual first-prefix offsets have their actual discrete prefix
probabilities. Pushing forward the measure identity gives normalization
and centering; no independent centering hypothesis for the shifts is
needed. -/
noncomputable section
namespace PeakFlat.StoppedShiftLaw
open MeasureTheory Measure Set Finset Module
open ActualStoppedLaw FirstStoppedMixture StoppedArrayTransport
open scoped ENNReal RealInnerProductSpace NNReal

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

def indexLaw (p : J→ℝ≥0∞) : Measure J := ∑ j,p j • Measure.dirac j

omit [MeasurableSingletonClass J] in
theorem indexLaw_probability (p : J→ℝ≥0∞) (h : ∑ j,p j=1) :
    IsProbabilityMeasure (indexLaw p) := by
  rw [isProbabilityMeasure_iff,indexLaw,Measure.finset_sum_apply]
  simpa only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,Set.indicator_univ,
    Pi.one_apply,smul_eq_mul,mul_one] using h

theorem indexLaw_integral (p : J→ℝ≥0∞) (h : ∀ j,p j≠⊤) (f : J→ℝ) :
    ∫ j,f j ∂indexLaw p = ∑ j,(p j).toReal*f j := by
  rw [indexLaw,integral_finset_sum_measure]
  · simp only [integral_smul_measure,integral_dirac,smul_eq_mul]
  · exact fun j _=>(integrable_dirac (by simp)).smul_measure (h j)

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W]
  [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem sum_weights_of_actual_mixture
    (ν : Measure W) [IsProbabilityMeasure ν]
    (μ : J→Measure W) [∀ j,IsProbabilityMeasure (μ j)]
    (p : J→ℝ≥0∞) (h : ∑ j,p j • μ j=ν) : ∑ j,p j=1 := by
  have H := congrArg (fun η : Measure W=>η univ) h
  change (∑ j,p j • μ j) univ=ν univ at H
  rw [Measure.finset_sum_apply] at H
  simpa only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] using H

theorem inner_moment_of_centered_affine_map (ν : Measure V) [IsProbabilityMeasure ν]
    {Q : ℝ} (hν : ∀ᵐ x ∂ν,‖x‖≤Q)
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (A : V→L[ℝ] W) (w v : W) :
    Integrable (fun y=>inner ℝ v y) (ν.map (fun x=>A x+w)) ∧
    ∫ y,inner ℝ v y ∂ν.map (fun x=>A x+w) = inner ℝ v w := by
  have hM : Measurable (fun x=>A x+w) := by fun_prop
  have hV : Continuous (fun y=>inner ℝ v y) := by fun_prop
  have hI : Integrable (fun x=>inner ℝ (A.adjoint v) x) ν := by
    refine (integrable_const (‖A.adjoint v‖*Q)).mono' (by fun_prop) ?_
    filter_upwards [hν] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hE (x : V) : inner ℝ v (A x+w)=inner ℝ (A.adjoint v) x+inner ℝ v w := by
    rw [inner_add_right,←A.adjoint_inner_left]
  constructor
  · apply (integrable_map_measure hV.aestronglyMeasurable hM.aemeasurable).mpr
    change Integrable (fun x=>inner ℝ v (A x+w)) ν
    simp_rw [hE]
    exact hI.add (integrable_const (inner ℝ v w))
  · rw [integral_map hM.aemeasurable hV.aestronglyMeasurable]
    simp_rw [hE]
    rw [integral_add hI (integrable_const _),hCenter,zero_add,integral_const,probReal_univ,one_smul]

theorem centered_indexLaw_of_actual_mixture
    (ν : Measure V) [IsProbabilityMeasure ν]
    {Q : ℝ} (hν : ∀ᵐ x ∂ν,‖x‖≤Q)
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (L : V→L[ℝ] W) (A : J→V→L[ℝ] W) (w : J→W)
    (p : J→ℝ≥0∞) (hp : ∀ j,p j≠⊤)
    (h : ∑ j,p j • ν.map (fun x=>A j x+w j)=ν.map L) :
    IsProbabilityMeasure (indexLaw p) ∧ ∀ v : W,(∫ j,inner ℝ v (w j) ∂indexLaw p)=0 := by
  letI : IsProbabilityMeasure (ν.map L) := isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  letI (j : J) : IsProbabilityMeasure (ν.map (fun x=>A j x+w j)) :=
    isProbabilityMeasure_map (by fun_prop)
  refine ⟨indexLaw_probability p (sum_weights_of_actual_mixture _ _ p h),fun v=>?_ ⟩
  have hi (j : J) := inner_moment_of_centered_affine_map ν hν hCenter (A j) (w j) v
  have hz := (inner_moment_of_centered_affine_map ν hν hCenter L (0:W) v).2
  simp only [add_zero,inner_zero_right] at hz
  have H := integral_finset_sum_measure (s:=(univ : Finset J))
    (fun j _=>(hi j).1.smul_measure (hp j))
  rw [h,hz] at H
  simp only [integral_smul_measure,smul_eq_mul,fun j=>(hi j).2] at H
  rw [indexLaw_integral p hp]
  exact H.symm

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem prefixRows_mixture {I : Type*} {M : ℕ}
    (ν : Measure V)
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    (L : I→V→L[ℝ] W) (initial : I→ℝ) (N : ℕ) (ρ : ℝ) (i : I) :
    let row := prefixRows p A w r L initial N ρ i
    (∑ j : Fin row.length,(row.get j).1 • ν.map (eval (row.get j).2))=ν.map (L i) := by
  let row := prefixRows p A w r L initial N ρ i
  have H := actual_first_stopped_mixture ν p A w r hν (fun s=>decide (s.scale≤ρ))
    (⟨L i,0,initial i⟩ : AffineState V W) N
  change (row.map (fun q=>q.1 • ν.map (eval q.2))).sum
      = ν.map (fun x=>L i x+0) at H
  simp only [add_zero] at H
  change (∑ j : Fin row.length,(row.get j).1 • ν.map (eval (row.get j).2))=ν.map (L i)
  rw [←H]
  conv_rhs => rw [←List.ofFn_get row]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply]

/-- Centered bounded offsets for the genuine independent first-prefix laws,
with a Gaussian bound uniform in array size and all stopping depths. -/
theorem actual_prefix_offsets_subgaussian {I : Type*} [Fintype I] [Nonempty I] {M : ℕ}
    [Nontrivial W] (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin M→ℝ≥0∞) (A : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    {a : ℝ} (hSupp : ∀ᵐ x ∂ν,‖x‖≤a)
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    {β : ℝ} (R D : ℝ≥0) (hA : ∀ j,‖A j‖≤β) (hw : ∀ j,‖w j‖≤(1-β)*(R:ℝ))
    (L : I→V→L[ℝ] W) (initial : I→ℝ) (N : ℕ) (ρ s : ℝ) (hs : 0≤s)
    (hL : ∀ i,‖L i‖≤(D:ℝ)/Real.sqrt (Fintype.card I)) :
    let row := prefixRows p A w r L initial N ρ
    let μ (i : I) := indexLaw (fun j : Fin (row i).length=>((row i).get j).1)
    (Measure.pi μ).real {x : ∀ i,Fin (row i).length | s≤‖∑ i,((row i).get (x i)).2.offset‖} ≤
      2*(finrank ℝ W : ℝ)*Real.exp (-(s/(finrank ℝ W : ℝ))^2/(2*((R*D:ℝ≥0):ℝ)^2)) := by
  dsimp only
  let row := prefixRows p A w r L initial N ρ
  let I' (i : I) := Fin (row i).length
  let q (i : I) (j : I' i) := ((row i).get j).1
  let X (i : I) (j : I' i) := ((row i).get j).2.offset
  let B (i : I) (j : I' i) := ((row i).get j).2.linear
  let μ (i : I) := indexLaw (q i)
  have hQ (i : I) (j : I' i) : q i j≠⊤ :=
    prefixRows_weight_ne_top p A w r L initial N ρ i hp _ (List.get_mem (row i) j)
  have hMix (i : I) : (∑ j : I' i,q i j • ν.map (fun x=>B i j x+X i j))=ν.map (L i) :=
    prefixRows_mixture ν p A w r hν L initial N ρ i
  have hI (i : I) := centered_indexLaw_of_actual_mixture ν hSupp hCenter
    (L i) (B i) (X i) (q i) (hQ i) (hMix i)
  letI (i : I) : IsProbabilityMeasure (μ i) := (hI i).1
  have hh (i : I) : ∀ᵐ j ∂μ i,‖X i j‖≤((R*D:ℝ≥0):ℝ)/Real.sqrt (Fintype.card I) := by
    refine ae_of_all _ fun j=> (StoppedShiftBounds.prefix_offset_norm p A w r R.2 hA hw
      L initial N ρ i j).trans ?_
    rw [NNReal.coe_mul,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hL i) R.2
  exact ArraySubgaussianTail.vector_sum_subgaussian μ X (fun _=>measurable_of_countable _) (R*D) hh
    (fun i=>(hI i).2) hs

#print axioms actual_prefix_offsets_subgaussian
#print axioms centered_indexLaw_of_actual_mixture
#print axioms prefixRows_mixture
end PeakFlat.StoppedShiftLaw
