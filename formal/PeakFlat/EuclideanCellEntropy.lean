import PeakFlat.LowPassProbability
import PeakFlat.FourierCellEntropy
import PeakFlat.Packing
import Mathlib.Tactic

/-! The finite-grid entropy loss in Euclidean space with its actual
low-pass witness; there is no assumed normalizing measure. -/
noncomputable section
namespace PeakFlat.EuclideanCellEntropy
open MeasureTheory Measure Set Filter Topology Metric Real Finset
open EntropyBarrier Packing FourierCellEntropy LowPassSchwartz LowPassProbability
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_spatial_lipschitz (ξ x y : V) :
    ‖phase ξ x-phase ξ y‖≤4*π*‖ξ‖*dist x y := by
  have H := phase_lipschitz.dist_le_mul (2*π*inner ℝ x ξ) (2*π*inner ℝ y ξ)
  simp only [dist_eq_norm,NNReal.coe_ofNat,Real.norm_eq_abs] at H
  have e : 2*π*inner ℝ x ξ-2*π*inner ℝ y ξ = 2*π*inner ℝ (x-y) ξ := by
    rw [inner_sub_left]
    ring
  rw [e,abs_mul,abs_of_nonneg (show 0≤2*π by nlinarith only [pi_pos])] at H
  have H' := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x-y) ξ)
    (show 0≤2*π by nlinarith only [pi_pos])
  rw [dist_eq_norm]
  unfold phase
  linarith only [H,H',show 4*π*‖ξ‖*‖x-y‖=2*(2*π*(‖x-y‖*‖ξ‖)) by ring]

theorem uniform_euclidean_cell_entropy {I : Type*} (R : ℝ) (hR : 0≤R)
    (vConst dConst : ℝ) (hvConst : 0<vConst) :
    ∃ C : ℝ,∀ (B : Finset I) (p : I→ℝ) (cell : I→Set V) (center : I→V)
      {r γ : ℝ} {n : ℕ} (ξ : ℕ→V),
      0<r → 0≤γ → γ≤1 →
      (∀ j,4*‖ξ j‖≤‖ξ (j+1)‖) → 4≤‖ξ 0‖ →
      (∀ i∈B,0<p i) → (∑ i∈B,p i=1) →
      (∀ i∈B,MeasurableSet (cell i)) →
      Set.Pairwise (↑B : Set I) (fun i j=>Disjoint (cell i) (cell j)) →
      (∀ i∈B,cell i⊆closedBall (0:V) R) →
      (∀ i∈B,vConst*r^Module.finrank ℝ V≤volume.real (cell i)) →
      (∀ i∈B,∀ x∈cell i,dist (center i) x≤dConst*r) →
      (∀ j : Fin n,γ/2≤‖∑ i∈B,(p i:ℂ)*phase (ξ j) (center i)‖) →
      entropy B p≤(Module.finrank ℝ V:ℝ)*log (r⁻¹)+C+
        (γ/2)*(4*π*dConst*r*(∑ j : Fin n,‖ξ j‖))-(n:ℝ)*γ^2/16 := by
  obtain ⟨μ,hμ,hBand,c,hc,hcMass⟩ := exists_lowPass_probability (V:=V) R hR
  letI : IsProbabilityMeasure μ := hμ
  refine ⟨-log (c*vConst),fun B p cell center r γ n ξ hr hγ hγ' hξ hfirst hp hm hMeas hDisj
    hRcell hVol hDist hPeak=>?_⟩
  have hMass (i : I) (hi : i∈B) :
      (c*vConst)*r^Module.finrank ℝ V≤μ.real (cell i) := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hVol i hi) hc.le).trans (hcMass _ (hRcell i hi) (hMeas i hi))
  have H := fourier_grid_entropy_drop μ ξ hξ hfirst phase phase_measurable phase_norm phase_zero
    phase_add phase_neg hBand B p cell center hp hm hMeas hDisj hγ hγ'
    (mul_pos (mul_pos hc hvConst) (pow_pos hr _)) hMass hPeak (fun j=>4*π*dConst*r*‖ξ j‖)
    (fun j i hi x hx=>by
      have H := phase_spatial_lipschitz (ξ j) (center i) x
      refine H.trans ?_
      have H' := mul_le_mul_of_nonneg_left (hDist i hi x hx)
        (show 0≤4*π*‖ξ j‖ by positivity)
      linarith only [H',show 4*π*dConst*r*‖ξ j‖=4*π*‖ξ j‖*(dConst*r) by ring])
  rw [log_mul (mul_pos hc hvConst).ne' (pow_pos hr _).ne',log_pow,←Finset.mul_sum] at H
  rw [log_inv]
  ring_nf at H ⊢
  exact H

#print axioms phase_spatial_lipschitz
#print axioms uniform_euclidean_cell_entropy
end PeakFlat.EuclideanCellEntropy
