import PeakFlat.EuclideanCellEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The cutoff-to-rounding passage for an actual probability law
and an actual measurable partition into occupied cells. -/
noncomputable section
namespace PeakFlat.ActualCellPhase
open MeasureTheory Measure Filter Topology Set Real Finset
open LowPassSchwartz EuclideanCellEntropy EntropyBarrier EntropyPhase

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {I : Type*}

omit [FiniteDimensional ℝ V] in
theorem rounded_cells_peak (ν : Measure V) [IsProbabilityMeasure ν]
    (B : Finset I) (cell : I→Set V) (center : I→V)
    (hMeas : ∀ i∈B,MeasurableSet (cell i))
    (hDisj : Set.Pairwise (↑B : Set I) (fun i j=>Disjoint (cell i) (cell j)))
    (hCover : ∀ᵐ x ∂ν,∃ i∈B,x∈cell i)
    {r γ : ℝ} (hr : 0<r) (hv : V)
    (hd : ∀ i∈B,∀ x∈cell i,dist (center i) x≤r)
    (hcut : ‖hv‖≤γ/(8*π*r))
    (hPeak : γ≤‖∫ x,phase hv x ∂ν‖) :
    γ/2≤‖∑ i∈B,(ν.real (cell i):ℂ)*phase hv (center i)‖ := by
  classical
  let F (i : I) (x : V) := (cell i).indicator (fun _=>phase hv (center i)) x
  let g (x : V) := ∑ i∈B,F i x
  have hFi (i : I) (hi : i∈B) : Integrable (F i) ν :=
    (integrable_const _).indicator (hMeas i hi)
  have gi : Integrable g ν := integrable_finset_sum B hFi
  have gf : (∫ x,g x ∂ν)=∑ i∈B,(ν.real (cell i):ℂ)*phase hv (center i) := by
    change (∫ x,∑ i∈B,F i x ∂ν)=_
    rw [integral_finset_sum _ hFi]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show F i=(cell i).indicator (fun _=>phase hv (center i)) from rfl,
      integral_indicator (hMeas i hi),setIntegral_const]
    exact Complex.real_smul
  have hP : Integrable (phase hv) ν :=
    ⟨(phase_measurable hv).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ (fun x=>(phase_norm hv x).le))⟩
  rw [←gf]
  apply rounded_complex_peak ν _ _ hP gi hPeak
  filter_upwards [hCover] with x h
  obtain ⟨i,hi,hx⟩ := h
  have h' : g x=phase hv (center i) := by
    dsimp only [g]
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji=>?_)]
    · exact indicator_of_mem hx _
    · have H : x∉cell j := fun hJ=>Set.disjoint_left.mp (hDisj hj hi hji) hJ hx
      exact indicator_of_notMem H _
  rw [h',norm_sub_rev]
  refine (phase_spatial_lipschitz hv (center i) x).trans ?_
  have H : 4*π*‖hv‖*dist (center i) x≤4*π*(γ/(8*π*r))*r := by
    calc
      _ ≤ 4*π*‖hv‖*r := mul_le_mul_of_nonneg_left (hd i hi x hx) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcut (by positivity)) hr.le
  have E : 4*π*(γ/(8*π*r))*r=γ/2 := by
    field_simp [pi_pos.ne',hr.ne']
    ring
  exact H.trans_eq E

#print axioms rounded_cells_peak
end PeakFlat.ActualCellPhase
