import PeakFlat.Bridge.StableLimits
import PeakFlat.Bridge.GridShannon
import PeakFlat.MeshInfinityDimensions
import PeakFlat.MeshRenyiDimensions
import PeakFlat.MeshShannonDimensions

/-! Translation invariance at every positive order, for either limit
and with any valid occupied-grid bounds on the two probabilities. -/

noncomputable section
namespace PeakBridge.Grid
open MeasureTheory Measure Finset PeakFlat.EuclideanGrid PeakFlat.FourierGaugeTranslation
  PeakFlat.MeshMaxMass PeakFlat.MeshRenyiCollision PeakFlat.ActualMeshRate
  PeakFlat.MeshInfinityDimensions PeakFlat.MeshRenyiDimensions PeakFlat.MeshShannonDimensions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem max_positive (ν : Measure V) [IsProbabilityMeasure ν] {r R : ℝ}
    (hr : 0<r) (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) : 0 < maxMass ν r := by
  have h : (occupied ν R r).Nonempty := by
    by_contra he
    have hm := occupied_probability_sum ν hr hR
    simp [not_nonempty_iff_eq_empty.mp he] at hm
  obtain ⟨z,hz⟩ := h
  exact (occupied_positive ν hz).trans_le (mass_le_max_mass ν r z)

theorem infinity_error (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {R S r : ℝ} (hr : 0<r)
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) :
    |meshInfinityEntropy ν r - meshInfinityEntropy (translate ν c) r| ≤ Real.log (count V) := by
  letI := translate_probability ν c
  have hK := count_pos V
  have hp := max_positive ν hr hR
  have hq := max_positive (translate ν c) hr hS
  have ha := Real.log_le_log hp (max_bound ν c hr)
  have hb := Real.log_le_log hq (max_bound (translate ν c) (-c) hr)
  rw [Real.log_mul hK.ne' hq.ne'] at ha
  rw [translate_cancel,Real.log_mul hK.ne' hp.ne'] at hb
  unfold meshInfinityEntropy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem renyi_translate (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {R S q : ℝ}
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) (hq : 0<q) :
    renyiLowerDim ν R q = renyiLowerDim (translate ν c) S q ∧
    renyiUpperDim ν R q = renyiUpperDim (translate ν c) S q :=
  stable_dimensions (f:=fun r => meshRenyi ν R r q)
    (g:=fun r => meshRenyi (translate ν c) S r q) (fun _ hr => renyi_error ν c hr hq hR hS)

theorem shannon_translate (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {R S : ℝ}
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) :
    shannonLowerDim ν R = shannonLowerDim (translate ν c) S ∧
    shannonUpperDim ν R = shannonUpperDim (translate ν c) S :=
  stable_dimensions (f:=meshEntropy ν R) (g:=meshEntropy (translate ν c) S)
    (fun _ hr => shannon_error ν c hr hR hS)

theorem infinity_translate (ν : Measure V) [IsProbabilityMeasure ν] (c : V) {R S : ℝ}
    (hR : ∀ᵐ x ∂ν, ‖x‖ ≤ R) (hS : ∀ᵐ x ∂translate ν c, ‖x‖ ≤ S) :
    lowerInfinityDim ν = lowerInfinityDim (translate ν c) ∧
    upperInfinityDim ν = upperInfinityDim (translate ν c) :=
  stable_dimensions (f:=meshInfinityEntropy ν) (g:=meshInfinityEntropy (translate ν c))
    (fun _ hr => infinity_error ν c hr hR hS)

end PeakBridge.Grid
