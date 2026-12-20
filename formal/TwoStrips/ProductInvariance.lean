import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Independent circle coordinates and invariance of their almost sure sum. -/

namespace TwoStrips.ProductInvariance

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

abbrev C := AddCircle (1 : ℝ)
abbrev Ω := ℕ → C

variable (ν : ℕ → Measure C) [∀ i, IsProbabilityMeasure (ν i)]

/-- On the product space the coordinates are jointly independent. -/
theorem coordinates_independent :
    iIndepFun (fun i (x : Ω) ↦ x i) (Measure.infinitePi ν) :=
  iIndepFun_infinitePi (P := ν) (X := fun _ ↦ id) (fun _ ↦ measurable_id)

/-- The law of the i-th coordinate is exactly its specified factor. -/
theorem coordinate_law (i : ℕ) :
    (Measure.infinitePi ν).map (fun x : Ω ↦ x i) = ν i :=
  Measure.infinitePi_map_eval ν i

/-- Applying the circle endomorphism independently in each coordinate
preserves the full product law whenever it preserves all the factors. -/
theorem path_preserving (k : ℕ)
    (hk : ∀ i, (ν i).map (fun z : C ↦ k • z) = ν i) :
    MeasurePreserving (fun (x : Ω) i ↦ k • x i) (Measure.infinitePi ν) (Measure.infinitePi ν) := by
  have hm : Measurable (fun z : C ↦ k • z) := by fun_prop
  refine ⟨measurable_pi_iff.mpr (fun i ↦ hm.comp (measurable_pi_apply i)), ?_⟩
  rw [Measure.infinitePi_map_pi ν (f := fun _ (z : C) ↦ k • z) (fun _ ↦ hm)]
  simp only [hk]

/-- The a.s. limit of the partial sums commutes a.s. with multiplication,
because both sides are limits of the same sequence on a common conull set. -/
theorem sum_equivariant_ae (k : ℕ)
    (hk : ∀ i, (ν i).map (fun z : C ↦ k • z) = ν i)
    {S : Ω → C}
    (hlim : ∀ᵐ x ∂Measure.infinitePi ν, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, x i)
      atTop (𝓝 (S x))) :
    (fun x ↦ k • S x) =ᵐ[Measure.infinitePi ν] (fun x ↦ S (fun i ↦ k • x i)) := by
  have hc : Continuous (fun z : C ↦ k • z) := by fun_prop
  filter_upwards [hlim, (path_preserving ν k hk).quasiMeasurePreserving.ae hlim] with x hx hTx
  apply tendsto_nhds_unique _ hTx
  simpa only [Function.comp_def, Finset.smul_sum] using (hc.tendsto (S x)).comp hx

/-- For an a.e.-measurable sum, its pushforward law is invariant.
In particular a measurable sum may be supplied via `hS.aemeasurable`. -/
theorem sum_law_invariant (k : ℕ)
    (hk : ∀ i, (ν i).map (fun z : C ↦ k • z) = ν i)
    {S : Ω → C} (hS : AEMeasurable S (Measure.infinitePi ν))
    (hlim : ∀ᵐ x ∂Measure.infinitePi ν, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, x i)
      atTop (𝓝 (S x))) :
    ((Measure.infinitePi ν).map S).map (fun z : C ↦ k • z) = (Measure.infinitePi ν).map S := by
  let T : Ω → Ω := fun x i ↦ k • x i
  have hT : MeasurePreserving T (Measure.infinitePi ν) (Measure.infinitePi ν) :=
    path_preserving ν k hk
  have hm : Measurable (fun z : C ↦ k • z) := by fun_prop
  have hST : AEMeasurable S ((Measure.infinitePi ν).map T) := by rwa [hT.map_eq]
  calc
    _ = (Measure.infinitePi ν).map ((fun z : C ↦ k • z) ∘ S) :=
      hm.aemeasurable.map_map_of_aemeasurable hS
    _ = (Measure.infinitePi ν).map (S ∘ T) :=
      Measure.map_congr (sum_equivariant_ae ν k hk hlim)
    _ = ((Measure.infinitePi ν).map T).map S :=
      (hST.map_map_of_aemeasurable hT.measurable.aemeasurable).symm
    _ = _ := by rw [hT.map_eq]

end TwoStrips.ProductInvariance
