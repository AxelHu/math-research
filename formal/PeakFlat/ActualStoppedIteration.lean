import PeakFlat.FiniteShiftKernel
import PeakFlat.ActualArrayRecursion
import PeakFlat.ActualArrayTail
import PeakFlat.GeometricSmallBall
import Mathlib.Tactic

/-! The positive operator used by the signed-window proof is exactly
the stopped prefix operator on the original probability measures. -/
noncomputable section
namespace PeakFlat.ActualStoppedIteration
open MeasureTheory Measure Set Metric Module Finset
open ActualArray ActualArrayRecursion ActualArrayTail ActualStoppedLaw StoppedArrayTransport StoppedShiftLaw
open FiniteShiftKernel SignedFourierTransport
open scoped ENNReal NNReal RealInnerProductSpace

variable {V W A I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
variable {M : ℕ}
local instance : DecidableEq I := Classical.decEq I

section Prefix
variable (p : Fin M→ℝ≥0∞) (B : Fin M→V→L[ℝ] V) (w : Fin M→V) (r : Fin M→ℝ)
variable (L : A→I→V→L[ℝ] W) (initial : A→I→ℝ) (N : ℕ) (ρ : ℝ)

abbrev rows (a : A) := prefixRows p B w r (L a) (initial a) N ρ
abbrev choices (a : A) (i : I) := Fin ((rows p B w r L initial N ρ a i).length)

abbrev prefixP (a : A) (i : I) (j : choices p B w r L initial N ρ a i) :=
  ((rows p B w r L initial N ρ a i).get j).1

abbrev prefixO (a : A) (f : ∀ i,choices p B w r L initial N ρ a i) :=
  ∑ i,((rows p B w r L initial N ρ a i).get (f i)).2.offset

abbrev prefixChild (a : A) (f : ∀ i,choices p B w r L initial N ρ a i) (i : I) :=
  ρ⁻¹ • ((rows p B w r L initial N ρ a i).get (f i)).2.linear

abbrev prefixKernel (K : ∀ a,(∀ i,choices p B w r L initial N ρ a i)→A) :=
  kernel (prefixP p B w r L initial N ρ) K (prefixO p B w r L initial N ρ) ρ (finrank ℝ W)

abbrev prefixShift (a : A) :=
  shiftLaw (prefixP p B w r L initial N ρ) (prefixO p B w r L initial N ρ) a

omit [Fintype I] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem prefixP_sum (ν : Measure V) [IsProbabilityMeasure ν]
    (hν : ν=∑ j,p j • ν.map (fun x=>B j x+w j)) (a : A) (i : I) :
    ∑ j,prefixP p B w r L initial N ρ a i j = 1 := by
  let row := rows p B w r L initial N ρ a i
  let μ (j : Fin row.length) := ν.map (eval (row.get j).2)
  letI (j : Fin row.length) : IsProbabilityMeasure (μ j) :=
    isProbabilityMeasure_map (by unfold eval; fun_prop)
  letI : IsProbabilityMeasure (ν.map (L a i)) :=
    isProbabilityMeasure_map ((L a i).continuous.measurable.aemeasurable)
  exact sum_weights_of_actual_mixture (ν.map (L a i)) μ _ (prefixRows_mixture ν p B w r hν _ _ N ρ i)

theorem actual_prefix_kernel_probability (ν : Measure V) [IsProbabilityMeasure ν]
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>B j x+w j))
    (K : ∀ a,(∀ i,choices p B w r L initial N ρ a i)→A)
    (hK : ∀ a f i,L (K a f) i=prefixChild p B w r L initial N ρ a f i)
    (hρ : 0<ρ) (s : ℝ) :
    let F (t : ℝ) (z : A×W) := (arrayLaw ν (L z.1)).real (closedBall z.2 t)
    F (ρ*s)=(ρ^finrank ℝ W) • prefixKernel p B w r L initial N ρ K (F s) := by
  dsimp only
  funext z
  rcases z with ⟨a,y⟩
  rw [first_stopped_smallBall ν p B w r hp hν (L a) (initial a) N hρ]
  have hs : ρ*s/ρ=s := by field_simp
  simp only [hs,Pi.smul_apply,smul_eq_mul]
  unfold prefixKernel
  rw [kernel_apply]
  rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'),one_mul]
  apply Finset.sum_congr rfl
  intro f _
  have hFunc : (fun i=>ρ⁻¹ • ((rows p B w r L initial N ρ a i).get (f i)).2.linear)=L (K a f) :=
    (funext (hK a f)).symm
  rw [←hFunc]

theorem actual_prefix_kernel_window (ν : Measure V) [IsProbabilityMeasure ν]
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>B j x+w j))
    (K : ∀ a,(∀ i,choices p B w r L initial N ρ a i)→A)
    (hK : ∀ a f i,L (K a f) i=prefixChild p B w r L initial N ρ a f i)
    (hρ : 0<ρ) (χ : W→ℂ) (hχ : Integrable χ) (a : A) (y : W) :
    prefixKernel p B w r L initial N ρ K
      (fun z=>(band χ (arrayLaw ν (L z.1)) z.2).re) (a,y) =
    (band (fun ξ=>χ (ρ • ξ)) (arrayLaw ν (L a)) y).re := by
  have he := exact_band_transport_of_first_stopped_arrays ν p B w r hp hν
    (L a) (initial a) N hρ χ hχ y
  dsimp only at he
  have H := congrArg Complex.re he
  simp only [Complex.smul_re,smul_eq_mul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  unfold prefixKernel
  rw [kernel_apply]
  have hFn (f : ∀ i,choices p B w r L initial N ρ a i) :
      L (K a f)=prefixChild p B w r L initial N ρ a f := funext (hK a f)
  simp_rw [hFn]
  exact H

theorem actual_prefix_shift_gaussian [Nonempty I] [Nontrivial W]
    (ν : Measure V) [IsProbabilityMeasure ν]
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>B j x+w j))
    {a₀ : ℝ} (hSupp : ∀ᵐ x ∂ν,‖x‖≤a₀)
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    {β : ℝ} (R D : ℝ≥0) (hB : ∀ j,‖B j‖≤β) (hw : ∀ j,‖w j‖≤(1-β)*(R:ℝ))
    (hL : ∀ a i,‖L a i‖≤(D:ℝ)/Real.sqrt (Fintype.card I)) (a : A) {s : ℝ} (hs : 0≤s) :
    (prefixShift p B w r L initial N ρ a).real {z : W | s≤‖z‖} ≤
      2*(finrank ℝ W : ℝ)*Real.exp (-(s/(finrank ℝ W : ℝ))^2/(2*((R*D:ℝ≥0):ℝ)^2)) := by
  unfold prefixShift shiftLaw
  rw [measureReal_def,Measure.map_apply (measurable_of_countable _)
    (measurableSet_le measurable_const continuous_norm.measurable)]
  exact actual_prefix_offsets_subgaussian ν p B w r hp hν hSupp hCenter R D hB hw
    (L a) (initial a) N ρ s hs (hL a)

end Prefix

#print axioms actual_prefix_kernel_probability
#print axioms actual_prefix_kernel_window
#print axioms actual_prefix_shift_gaussian
end PeakFlat.ActualStoppedIteration
