import MultiplicativeConvolutions.SphericalNullCone
import Mathlib.MeasureTheory.Function.Jacobian

/-! Lebesgue-null versus surface-null in a genuine hemisphere chart. A null cone, after the differentiable slope-and-scale change off the pivot hyperplane, contains a unit radial interval times the complete set of bad slope parameters. -/
noncomputable section
namespace MultiplicativeConvolutions.SphericalChartMeasure
open Set MeasureTheory Metric
open MultiplicativeConvolutions.ProjectiveCharts MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.SphericalNullCone
open scoped ENNReal Classical
variable {q : ℕ}
def flatten (σ : ℝ) (z : X q) : X q:=Fin.cons (z 0/σ) (chart 0 z)
theorem flatten_diff (σ : ℝ) (z : X q) (hz : z 0≠0) : DifferentiableAt ℝ (flatten σ) z:=by
  apply differentiableAt_pi.mpr
  intro j
  refine Fin.cases ?_ (fun i=>?_) j
  · change DifferentiableAt ℝ (fun w : X q=>w 0/σ) z
    fun_prop
  · change DifferentiableAt ℝ (fun w : X q=>(w i.succ-0)/(w 0-0)) z
    fun_prop (disch:=simpa)
theorem flatten_seed (σ : ℝ) (hσ : σ≠0) (r : ℝ) (hr : r≠0) (y : Y q) :
    flatten σ (r • seed σ y)=Fin.cons r y:=by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · change r*σ/σ=r
    exact mul_div_cancel_right₀ _ hσ
  · change (r*(σ*y i)-0)/(r*σ-0)=y i
    field_simp
    ring
def split : (X q) ≃ᵐ ℝ × (Y q):=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1)=>ℝ) 0
theorem split_cons (r : ℝ) (y : Y q) : split (Fin.cons r y)=(r,y):=by
  apply Prod.ext
  · rfl
  · funext j;change (show X q from Fin.cons r y) ((0 : Fin (q+1)).succAbove j)=y j
    simp
theorem slope_surface_null (σ : ℝ) (hσ : σ≠0) (S : Set (Sphere q))
    (hS : (volume : Measure (Space q)).toSphere S=0) : (volume : Measure (Y q)) (ray σ hσ ⁻¹' S)=0:=by
  let B:=(eucl ⁻¹' cone S)∩{z : X q | z 0≠0}
  have hB : (volume : Measure (X q)) B=0:=measure_mono_null inter_subset_left (surface_cone_null S hS)
  have hN : (volume : Measure (X q)) (flatten σ '' B)=0:=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz=>(flatten_diff σ z hz.2).differentiableWithinAt) hB
  let T:=ray σ hσ ⁻¹' S
  let R:=Ioo (0:ℝ) 1
  have hinc : split ⁻¹' (R ×ˢ T)⊆flatten σ '' B:=by
    intro z hz
    change split z∈R ×ˢ T at hz
    generalize he : split z=v at hz
    obtain ⟨r,y⟩:=v
    change r∈R ∧ y∈T at hz
    refine ⟨r • seed σ y,⟨?_,?_⟩,?_⟩
    · have hu : eucl (r • seed σ y)=r • eucl (seed σ y):=rfl
      change eucl (r • seed σ y)∈cone S
      rw [hu,mem_cone _ (smul_ne_zero hz.1.1.ne' (seed_ne σ hσ y)),unit_smul r hz.1.1 _ (seed_ne σ hσ y)]
      exact hz.2
    · change r*σ≠0
      exact mul_ne_zero hz.1.1.ne' hσ
    · rw [flatten_seed σ hσ r hz.1.1.ne' y]
      exact split.injective ((split_cons r y).trans he.symm)
  have hzero:=(volume_preserving_piFinSuccAbove (fun _ : Fin (q+1)=>ℝ) 0).measure_preimage_equiv (R ×ˢ T)
  change (volume : Measure (X q)) (split ⁻¹' (R ×ˢ T))=(volume : Measure (ℝ × Y q)) (R ×ˢ T) at hzero
  have hprod : (volume : Measure (ℝ × Y q)) (R ×ˢ T)=0:=hzero.symm.trans (measure_mono_null hinc hN)
  simpa only [R,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,one_mul] using hprod
end MultiplicativeConvolutions.SphericalChartMeasure
