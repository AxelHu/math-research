import ProductFibres.PinSharpness
import ProductFibres.PinSphere

/-! The radial stereographic patch is quantitatively bi-Lipschitz on
the domain used in the null-distance sharpness examples. -/
noncomputable section
namespace ProductFibres.PinRadialPatch

open Metric Set
open scoped NNReal ENNReal
open ProductFibres.PinSphere ProductFibres.PinSharpness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual two-sided metric estimate on the radial interval [1,2]
and a bounded patch perpendicular to a unit axis. -/
theorem patch_dist_bounds (e u v : E) (R a b : ℝ) (hR : 0 ≤ R) (he : ‖e‖=1)
    (hu : inner ℝ u e = 0) (hv : inner ℝ v e = 0) (hU : ‖u‖ ≤ R) (hV : ‖v‖ ≤ R)
    (ha : a ∈ Icc (1:ℝ) 2) (hb : b ∈ Icc (1:ℝ) 2) :
    max (dist a b) (dist u v) ≤
      max 1 ((1+R^2)/2) * dist (a • chart e u) (b • chart e v) ∧
    dist (a • chart e u) (b • chart e v) ≤ 5*max (dist a b) (dist u v) := by
  let D := dist (a • chart e u) (b • chart e v)
  let U := dist (chart e u) (chart e v)
  let B := max (dist a b) (dist u v)
  have hD : 0 ≤ D := dist_nonneg
  have hU' : 0 ≤ U := dist_nonneg
  have hB : 0 ≤ B := (dist_nonneg : 0 ≤ dist a b).trans (le_max_left _ _)
  have hAB : 1 ≤ a*b := by
    have h := mul_le_mul ha.1 hb.1 (by norm_num : (0:ℝ) ≤ 1) (by linarith [ha.1] : 0 ≤ a)
    simpa only [one_mul] using h
  have hAB' : a*b ≤ 4 := by
    have h := mul_le_mul ha.2 hb.2 (by linarith [hb.1] : 0 ≤ b) (by norm_num : (0:ℝ) ≤ 2)
    simpa only [show (2:ℝ)*2=4 by norm_num] using h
  have eq : D^2 = (dist a b)^2 + a*b*U^2 := by
    rw [Real.dist_eq,sq_abs]
    exact radial_dist_sq _ _ a b (chart_unit e u he hu) (chart_unit e v he hv)
  obtain ⟨hChartL,hChartU⟩ := chart_dist_bounds e u v R hR he hu hv hU hV
  have hR' : 0 < 1+R^2 := by positivity
  have hLowerRadius : dist a b ≤ D := by
    apply le_of_sq_le_sq _ hD
    rw [eq]
    linarith only [mul_nonneg (by linarith : 0 ≤ a*b) (sq_nonneg U)]
  have hLowerChord : U ≤ D := by
    apply le_of_sq_le_sq _ hD
    rw [eq]
    have H := mul_le_mul_of_nonneg_right hAB (sq_nonneg U)
    nlinarith only [H,sq_nonneg (dist a b)]
  have hPlane : dist u v ≤ ((1+R^2)/2)*D := by
    have H := mul_le_mul_of_nonneg_left (hChartL.trans hLowerChord)
      (by positivity : 0 ≤ (1+R^2)/2)
    have hInv : (1+R^2)/2 * (2/(1+R^2))=1 := by field_simp [hR'.ne']
    change ((1+R^2)/2)*((2/(1+R^2))*dist u v) ≤ _ at H
    rwa [←mul_assoc,hInv,one_mul] at H
  constructor
  · apply max_le
    · refine hLowerRadius.trans ?_
      have h := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) ((1+R^2)/2)) hD
      simpa only [one_mul] using h
    · exact hPlane.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hD)
  · apply le_of_sq_le_sq _ (by positivity)
    change D^2 ≤ (5*B)^2
    have HB1 : (dist a b)^2 ≤ B^2 :=
      pow_le_pow_left₀ dist_nonneg (le_max_left _ _) 2
    have HB2 : U ≤ 2*B := hChartU.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have HB3 : U^2 ≤ (2*B)^2 := pow_le_pow_left₀ hU' HB2 2
    have HB4 := mul_le_mul hAB' HB3 (sq_nonneg U) (by norm_num : (0:ℝ) ≤ 4)
    rw [eq]
    nlinarith only [HB1,HB4,sq_nonneg B]


/-- The explicit radial parametrization preserves the Hausdorff
dimension of any source set in the bounded patch domain. -/
theorem dimH_patch_image (e : E) (R : ℝ) (hR : 0 ≤ R) (he : ‖e‖=1)
    (S : Set (ℝ × E))
    (hS : ∀ z ∈ S, z.1 ∈ Icc (1:ℝ) 2 ∧ inner ℝ z.2 e = 0 ∧ ‖z.2‖ ≤ R) :
    dimH ((fun z : ℝ × E => z.1 • chart e z.2) '' S) = dimH S := by
  let F : ℝ × E → E := fun z => z.1 • chart e z.2
  let K : ℝ≥0 := ⟨max 1 ((1+R^2)/2),zero_le_one.trans (le_max_left _ _)⟩
  let F' : S → E := fun z => F z
  have iso : Isometry ((↑) : S → ℝ × E) := isometry_subtype_coe
  have hImg : F' '' (univ : Set S) = F '' S := by
    ext y; constructor
    · rintro ⟨x,-,rfl⟩
      exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
  have hSrc : ((↑) '' (univ : Set S) : Set (ℝ × E)) = S := Subtype.coe_image_univ _
  have hlip : LipschitzWith 5 F' := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    obtain ⟨hx,hoX,hxR⟩ := hS x x.property
    obtain ⟨hy,hoY,hyR⟩ := hS y y.property
    simpa only [F,F',Subtype.dist_eq,Prod.dist_eq,NNReal.coe_ofNat] using
      (patch_dist_bounds e x.val.2 y.val.2 R x.val.1 y.val.1 hR he hoX hoY hxR hyR hx hy).2
  have hanti : AntilipschitzWith K F' := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    obtain ⟨hx,hoX,hxR⟩ := hS x x.property
    obtain ⟨hy,hoY,hyR⟩ := hS y y.property
    simpa only [F,F',K,Subtype.dist_eq,Prod.dist_eq] using
      (patch_dist_bounds e x.val.2 y.val.2 R x.val.1 y.val.1 hR he hoX hoY hxR hyR hx hy).1
  have hDim := iso.dimH_image (univ : Set S)
  rw [hSrc] at hDim
  calc
    _ = dimH (F' '' (univ : Set S)) := congrArg dimH hImg.symm
    _ = dimH (univ : Set S) := le_antisymm (hlip.dimH_image_le _) (hanti.le_dimH_image _)
    _ = dimH S := hDim.symm


/-- The paper's radial image preserves the dimension of the given
product patch and yields the codimension lower bound for null pins.
The hypothesis that the radius set comes from an affine
self-similar projection is not needed for this geometric step. -/
theorem radial_patch_sharpness [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    (A : Set ℝ) (hA : MeasureTheory.volume A=0)
    (e : E) (heW : e ∈ W) (he : ‖e‖=1)
    (R : ℝ) (hR : 0 ≤ R) (S : Set (ℝ × E))
    (hS : ∀ z ∈ S, z.1 ∈ A ∧ z.1 ∈ Icc (1:ℝ) 2 ∧ z.2 ∈ W ∧
      inner ℝ z.2 e=0 ∧ ‖z.2‖ ≤ R) :
    let Y := (fun z : ℝ × E => z.1 • chart e z.2) '' S
    dimH Y=dimH S ∧
    ((Module.finrank ℝ E-Module.finrank ℝ W:ℕ):ℝ≥0∞) ≤
      dimH {p : E | MeasureTheory.volume ((fun y => dist y p) '' Y) = 0} := by
  dsimp
  constructor
  · apply dimH_patch_image e R hR he S
    intro z hz
    obtain ⟨_,h1,_,h2,h3⟩ := hS z hz
    exact ⟨h1,h2,h3⟩
  · apply null_radial_pins_dimH W A _ hA e heW he
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨ha,_,hv,ho,_⟩ := hS z hz
    have hw : chart e z.2 ∈ W := by
      unfold chart
      exact W.smul_mem _ (W.add_mem (W.smul_mem _ hv) (W.smul_mem _ heW))
    exact ⟨z.1,ha,chart e z.2,hw,chart_unit e z.2 he ho,rfl⟩

end ProductFibres.PinRadialPatch
