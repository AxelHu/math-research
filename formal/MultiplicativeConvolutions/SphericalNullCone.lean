import MultiplicativeConvolutions.ProjectiveCharts
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! A measurable null set for genuine sphere surface measure has a null positive cone by the Haar polar-coordinate decomposition. The estimate holds also in ordinary finite product coordinates. -/
noncomputable section
namespace MultiplicativeConvolutions.SphericalNullCone
open Set MeasureTheory Metric
open MultiplicativeConvolutions.ProjectiveCharts MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.EuclideanKernelProjection
open scoped ENNReal Classical
abbrev Space (q : ℕ):=EuclideanSpace ℝ (Fin (q+1))
abbrev Sphere (q : ℕ):=sphere (0 : Space q) 1
variable {q : ℕ}
def unit (x : Space q) (hx : x≠0) : Sphere q:=(homeomorphUnitSphereProd (Space q) ⟨x,hx⟩).1
theorem unit_val (x : Space q) (hx : x≠0) : (unit x hx).val=‖x‖⁻¹ • x:=by simp [unit]
theorem unit_smul (r : ℝ) (hr : 0<r) (x : Space q) (hx : x≠0) :
    unit (r • x) (smul_ne_zero hr.ne' hx)=unit x hx:=by
  apply Subtype.ext
  rw [unit_val,unit_val,norm_smul,Real.norm_eq_abs,abs_of_pos hr,smul_smul]
  congr 1
  field_simp
def cone (S : Set (Sphere q)) : Set (Space q):=
  Subtype.val '' ((homeomorphUnitSphereProd (Space q)) ⁻¹' (S ×ˢ univ))
theorem mem_cone (S : Set (Sphere q)) {x : Space q} (hx : x≠0) :
    x∈cone S ↔ unit x hx∈S:=by
  constructor
  · rintro ⟨z,hs,he⟩;subst x;exact hs.1
  · intro hs;exact ⟨⟨x,hx⟩,⟨hs,mem_univ _⟩,rfl⟩
theorem surface_cone_null (S : Set (Sphere q)) (hS : (volume : Measure (Space q)).toSphere S=0) :
    (volume : Measure (X q)) (eucl ⁻¹' cone S)=0:=by
  let P:=volume (α:=Space q)
  have hc : P (cone S)=0:=by
    rw [cone,←comap_subtype_coe_apply (measurableSet_singleton (0:Space q)).compl]
    apply P.measurePreserving_homeomorphUnitSphereProd.preimage_null
    rw [Measure.prod_prod,hS,zero_mul]
  exact (PiLp.volume_preserving_toLp (Fin (q+1))).preimage_null hc
def seed (σ : ℝ) (y : Y q) : X q:=Fin.cons σ (fun j=>σ*y j)
theorem seed_ne (σ : ℝ) (hσ : σ≠0) (y : Y q) : eucl (seed σ y)≠0:=by
  intro h
  exact hσ (congrArg (fun z : Space q=>z 0) h)
def ray (σ : ℝ) (hσ : σ≠0) (y : Y q) : Sphere q:=unit _ (seed_ne σ hσ y)
theorem seed_continuous (σ : ℝ) : Continuous (seed (q:=q) σ):=by
  apply continuous_pi
  intro i
  refine Fin.cases (by exact continuous_const) (fun j=>?_) i
  exact continuous_const.mul (continuous_apply j)
theorem ray_continuous (σ : ℝ) (hσ : σ≠0) : Continuous (ray (q:=q) σ hσ):=by
  have h : Continuous (fun y : Y q=>(⟨eucl (seed σ y),seed_ne σ hσ y⟩ : ({0}ᶜ : Set (Space q)))):=
    ((PiLp.continuous_toLp 2 _).comp (seed_continuous σ)).subtype_mk _
  exact continuous_fst.comp ((homeomorphUnitSphereProd (Space q)).continuous.comp h)
end MultiplicativeConvolutions.SphericalNullCone
