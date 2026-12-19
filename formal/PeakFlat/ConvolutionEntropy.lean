import PeakFlat.ActualFourierLaw
import PeakFlat.LogarithmicEntropyDeficit
import Mathlib.Tactic

/-! The Shannon half of the rate for actual convolution powers of a
self-similar law. The exponentially small coefficient is simultaneous
over all positive convolution orders; the additive offset can depend
on the order. -/
noncomputable section
namespace PeakFlat.ConvolutionEntropy
open MeasureTheory Measure Set Metric Real Filter Topology Finset
open LowPassSchwartz ActualFourierLaw LogarithmicEntropyDeficit EntropyBarrier
open scoped RealInnerProductSpace FourierTransform ENNReal MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def convolutionPower (ν : Measure V) : ℕ→Measure V
  | 0 => Measure.dirac 0
  | m+1 => convolutionPower ν m ∗ ν

theorem convolutionPower_probability (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ) :
    IsProbabilityMeasure (convolutionPower ν m) := by
  induction m with
  | zero => change IsProbabilityMeasure (Measure.dirac (0:V)); infer_instance
  | succ m ih =>
    letI := ih
    change IsProbabilityMeasure (convolutionPower ν m ∗ ν)
    infer_instance

theorem fourier_convolutionPower (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ) (ξ : V) :
    fourier (convolutionPower ν m) ξ=(fourier ν ξ)^m := by
  induction m with
  | zero =>
    change charFun (Measure.dirac (0:V)) ((2*π) • ξ)=_
    rw [charFun_dirac]
    simp
  | succ m ih =>
    letI : IsProbabilityMeasure (convolutionPower ν m) := convolutionPower_probability ν m
    change fourier (convolutionPower ν m ∗ ν) ξ=(fourier ν ξ)^(m+1)
    rw [fourier_conv,ih,pow_succ]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem actual_cell_masses_sum_one {I : Type*}
    (ν : Measure V) [IsProbabilityMeasure ν] (B : Finset I) (cell : I→Set V)
    (hm : ∀ i∈B,MeasurableSet (cell i))
    (hd : Set.Pairwise (↑B : Set I) (fun i j=>Disjoint (cell i) (cell j)))
    (hC : ∀ᵐ x ∂ν,∃ i∈B,x∈cell i) :
    ∑ i∈B,ν.real (cell i)=1 := by
  have e : ν (⋃ i∈B,cell i)=1 := by
    have hFull : ∀ᵐ x ∂ν,x∈⋃ i∈B,cell i := hC.mono fun x hx=>by
      obtain ⟨i,hi,hx⟩ := hx
      exact mem_iUnion₂.mpr ⟨i,hi,hx⟩
    have heq : (⋃ i∈B,cell i)=ᵐ[ν] univ := hFull.mono (fun x hx=>by
      exact propext (iff_of_true hx (mem_univ x)))
    rw [measure_congr heq,measure_univ]
  rw [measure_biUnion_finset hd hm] at e
  simp_rw [measureReal_def]
  rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top ν (cell i)),e,ENNReal.toReal_one]

theorem convolution_shannon_deficit_from_peaks {I : Type*}
    (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ)
    (R : ℝ) (hR : 0≤R) (vConst dConst : ℝ) (hvConst : 0<vConst) (hdConst : 0<dConst) (ξ : ℕ→V)
    (hL : ∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) (hfirst : 4≤‖ξ 0‖)
    {Q θ : ℝ} (hQ : 1<Q) (hUpper : ∀ j,‖ξ (j+1)‖≤Q*‖ξ j‖)
    (hθ : 0<θ) (hθ' : θ≤1) (hPeak : ∀ j,θ≤‖fourier ν (ξ j)‖) :
    let νm := convolutionPower ν m
    ∃ C : ℝ,∀ (B : Finset I) (cell : I→Set V) (center : I→V) {r : ℝ},
      0<r → ‖ξ 0‖≤θ^m/(8*π*dConst*r) →
      (∀ i∈B,0<νm.real (cell i)) →
      (∀ i∈B,MeasurableSet (cell i)) →
      Set.Pairwise (↑B : Set I) (fun i j=>Disjoint (cell i) (cell j)) →
      (∀ᵐ x ∂νm,∃ i∈B,x∈cell i) →
      (∀ i∈B,cell i⊆closedBall (0:V) R) →
      (∀ i∈B,vConst*r^Module.finrank ℝ V≤volume.real (cell i)) →
      (∀ i∈B,∀ x∈cell i,dist (center i) x≤dConst*r) →
      entropy B (fun i=>νm.real (cell i))≤
        ((Module.finrank ℝ V:ℝ)-θ^(2*m)/(16*log Q))*log r⁻¹+C := by
  intro νm
  letI : IsProbabilityMeasure νm := convolutionPower_probability ν m
  have hP (j : ℕ) : θ^m≤‖∫ x,phase (ξ j) x ∂νm‖ := by
    rw [←fourier_eq_integral,show νm=convolutionPower ν m from rfl,fourier_convolutionPower,norm_pow]
    exact pow_le_pow_left₀ hθ.le (hPeak j) m
  obtain ⟨C,hC⟩ := true_measure_logarithmic_deficit (I:=I) νm R hR vConst dConst hvConst hdConst ξ
    hL hfirst hQ hUpper (pow_pos hθ _) (pow_le_one₀ hθ.le hθ') hP
  refine ⟨C,fun B cell center r hr hcut hPos hM hDis hCover hCell hVol hDist=>?_⟩
  have H := hC B cell center hr hcut hPos (actual_cell_masses_sum_one νm B cell hM hDis hCover)
    hM hDis hCover hCell hVol hDist
  have he : (θ^m)^2=θ^(2*m) := by rw [←pow_mul,Nat.mul_comm]
  simpa only [he] using H

#print axioms convolutionPower_probability
#print axioms fourier_convolutionPower
#print axioms actual_cell_masses_sum_one
#print axioms convolution_shannon_deficit_from_peaks
end PeakFlat.ConvolutionEntropy
