module

public import PriceHull.Region
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# One differentiability point for every auxiliary slot

Work in coordinates on the affine span of the old convex hull, so that
relative interior is ordinary interior. The base map is arbitrary outside
the hull. Rademacher is applied only to distances on the hull.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set MeasureTheory Filter Topology RealInnerProductSpace

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MetricSpace X]

def sqDist (f : E → X) (b : X) (y : E) := dist b (f y) ^ 2

theorem common_derivative [Countable ι] {f : E → X} {K : Set E}
    (hf : FlatOn f K) (ho : (interior K).Nonempty) (b : ι → X) :
    ∃ a ∈ interior K, ∀ i, DifferentiableAt ℝ (sqDist f (b i)) a := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have lip (i : ι) : LipschitzOnWith 1 (fun x => dist (b i) (f x)) K := by
    apply LipschitzOnWith.mk_one
    intro x hx y hy
    exact (dist_dist_dist_le_right _ _ _).trans_eq (hf hx hy)
  have h : ∀ᵐ a ∂(Measure.addHaar : Measure E), ∀ i, a ∈ K →
      DifferentiableWithinAt ℝ (fun x => dist (b i) (f x)) K a :=
    ae_all_iff.mpr fun i => (lip i).ae_differentiableWithinAt_of_mem
  obtain ⟨a,ha,hi⟩ := (Measure.dense_of_ae h).exists_mem_open isOpen_interior ho
  exact ⟨a,hi,fun i => ((ha i (interior_subset hi)).differentiableAt
    (mem_interior_iff_mem_nhds.mp hi)).pow 2⟩

omit [FiniteDimensional ℝ E] in
theorem line_limit {g : E → ℝ} {a : E} (hg : DifferentiableAt ℝ g a) (v : E) :
    Tendsto (fun t : ℝ => (g (a + t • v) - g a) / t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ g a v)) := by
  have h : HasDerivAt (fun t : ℝ => g (a + t • v)) (fderiv ℝ g a v) 0 :=
    hg.hasFDerivAt.hasLineDerivAt v
  simpa [div_eq_inv_mul] using h.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)

theorem riesz_derivative (L : E →L[ℝ] ℝ) :
    ∃ w : E, ∀ v, L v = -2 * ⟪v,w⟫ := by
  let g := (InnerProductSpace.toDual ℝ E).symm L
  refine ⟨(-1/2 : ℝ) • g, fun v => ?_⟩
  have he : ⟪g,v⟫ = L v := InnerProductSpace.toDual_symm_apply
  rw [real_inner_smul_right, real_inner_comm, he]
  ring

end PhasePrices.Hull
