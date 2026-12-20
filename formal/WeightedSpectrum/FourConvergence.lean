import WeightedSpectrum.FourFekete

/-! Existence of the Rényi grid limit at order 1/17. The argument
uses the actual dyadic cells of the spatial law. -/

noncomputable section
namespace WeightedSpectrum.Four
open MeasureTheory Filter
open scoped Topology
open Affine (gridEntropy grid_renyi renyi bits upperDimension streamLaw)

namespace System
variable {S : System} {p : Law} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Stationary.converges (h : S.Stationary p μ) :
    Tendsto (fun n : ℕ => renyi μ n / n) atTop (𝓝 (upperDimension μ)) := by
  have hall := h.subadd.tendsto_lim h.bound
  have hc := tendsto_const_div_atTop_nhds_zero_nat (Real.log S.loss)
  have aux := ((hc.sub hall).div_const (Real.log 2)).div_const (1 - (17:ℝ)⁻¹)
  have he : (fun n : ℕ => renyi μ n / n) =
      (fun n : ℕ => ((Real.log S.loss / n - S.adjusted μ n / n) / Real.log 2) /
        (1 - (17:ℝ)⁻¹)) := by
    funext n
    rw [renyi, bits, adjusted]
    ring
  rw [upperDimension, he]
  rw [aux.limsup_eq]
  exact aux

theorem grid_converges (S : System) (p : Law) :
    Tendsto (fun n : ℕ => gridEntropy (streamLaw (symbolLaw p)) S.code n / n)
      atTop (𝓝 (upperDimension (S.imageLaw p))) := by
  have hr : ∀ z, S.code z ∈ Set.Icc (0 : ℝ) 2 :=
    fun z => ⟨(S.code_range z).1,(S.code_range z).2.trans (by norm_num)⟩
  simp only [grid_renyi _ S.code_measurable hr]
  exact (S.imageLaw_stationary p).converges

end System

namespace Example

theorem spatial_limit :
    ∃ D : ℝ, Tendsto
        (fun t : ℕ => gridEntropy (streamLaw (System.symbolLaw law)) model.code t / t)
        atTop (𝓝 D) ∧ D ≤ 7/8 ∧ D + 1/2^24 < sInf (model.strong law '' Set.Ioi 0) :=
  ⟨upperDimension (model.imageLaw law), model.grid_converges law,
    upper_bound (model.imageLaw_stationary law), every_stationary_gap (model.imageLaw_stationary law)⟩

end Example
end WeightedSpectrum.Four
