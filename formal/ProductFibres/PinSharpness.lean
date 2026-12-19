import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Geometric steps of the pin sharpness construction. A null set of
radii remains null for every pin perpendicular to the image subspace. -/
noncomputable section
namespace ProductFibres.PinSharpness

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact Pythagorean formula for a pin perpendicular to a unit
direction through the origin. -/
theorem dist_sq_of_orthogonal (u p : E) (a : ℝ)
    (hu : ‖u‖ = 1) (hp : (inner ℝ (u) (p)) = 0) :
    dist (a • u) p ^ 2 = a^2 + ‖p‖^2 := by
  rw [dist_eq_norm,norm_sub_sq_real,real_inner_smul_left,hp,norm_smul,hu,mul_one,
    Real.norm_eq_abs,sq_abs]
  ring

/-- All perpendicular pins have null distance images of any radial
configuration with a null radius set. -/
theorem null_radial_pins (W : Submodule ℝ E) (A : Set ℝ) (Y : Set E)
    (hA : volume A = 0) (u : E) (hu : u ∈ W) (hUnit : ‖u‖ = 1)
    (hY : ∀ y ∈ Y, ∃ a ∈ A, ∃ w ∈ W, ‖w‖=1 ∧ y=a • w) :
    ∀ p ∈ Wᗮ, volume ((fun y => dist y p) '' Y) = 0 := by
  intro p hp
  let r : ℝ → ℝ := fun a => dist (a • u) p
  have hLip : LipschitzWith 1 r := by
    apply LipschitzWith.mk_one
    intro a b
    apply (dist_dist_dist_le_left (a•u) (b•u) p).trans
    rw [dist_eq_norm,dist_eq_norm,← sub_smul,norm_smul,hUnit,mul_one]
  have hNull : volume (r '' A) = 0 := by
    have e := hLip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) A
    rw [hausdorffMeasure_real,hA,mul_zero] at e
    exact le_antisymm e (zero_le _)
  have hInc : ((fun y => dist y p) '' Y) ⊆ r '' A := by
    rintro z ⟨y,hy,rfl⟩
    obtain ⟨a,ha,w,hw,hW,rfl⟩ := hY y hy
    refine ⟨a,ha,?_⟩
    have e₀ := dist_sq_of_orthogonal u p a hUnit (W.inner_right_of_mem_orthogonal hu hp)
    have e₁ := dist_sq_of_orthogonal w p a hW (W.inner_right_of_mem_orthogonal hw hp)
    dsimp [r]
    have h₀ : 0 ≤ dist (a • u) p := dist_nonneg
    have h₁ : 0 ≤ dist (a • w) p := dist_nonneg
    nlinarith only [e₀,e₁,h₀,h₁]
  exact le_antisymm ((measure_mono hInc).trans_eq hNull) (zero_le _)

/-- The null-radius construction produces an exceptional pin set whose
dimension is at least the codimension of its supporting subspace. -/
theorem null_radial_pins_dimH [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (A : Set ℝ) (Y : Set E)
    (hA : volume A = 0) (u : E) (hu : u ∈ W) (hUnit : ‖u‖ = 1)
    (hY : ∀ y ∈ Y, ∃ a ∈ A, ∃ w ∈ W, ‖w‖=1 ∧ y=a • w) :
    ((finrank ℝ E-finrank ℝ W : ℕ):ℝ≥0∞) ≤
      dimH {p : E | volume ((fun y => dist y p) '' Y) = 0} := by
  have e := W.finrank_add_finrank_orthogonal
  have iso : Isometry ((↑) : Wᗮ → E) := isometry_subtype_coe
  have hD : dimH ((↑) '' (univ : Set Wᗮ) : Set E) = finrank ℝ Wᗮ := by
    rw [iso.dimH_image]
    exact Real.dimH_univ_eq_finrank (↥Wᗮ)
  have B := null_radial_pins W A Y hA u hu hUnit hY
  have inc : ((↑) '' (univ : Set Wᗮ) : Set E) ⊆
      {p : E | volume ((fun y => dist y p) '' Y) = 0} := by
    rintro _ ⟨p,-,rfl⟩
    exact B p p.property
  rw [show finrank ℝ E-finrank ℝ W = finrank ℝ Wᗮ by omega,←hD]
  exact dimH_mono inc

/-- Exact squared distance identity for two positive radial directions.
It supplies both terms needed for the bi-Lipschitz patch estimate. -/
theorem radial_dist_sq (u v : E) (a b : ℝ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    dist (a • u) (b • v) ^ 2 = (a-b)^2 + a*b*dist u v^2 := by
  simp only [dist_eq_norm,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,hu,hv,mul_one,Real.norm_eq_abs,sq_abs,one_pow]
  ring

end ProductFibres.PinSharpness
