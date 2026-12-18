import ProductFibres.Charts
import ProductFibres.PinRadialPatch
import ConditionalPowers.Coarea
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Equality in the product dimension with a cube. The lower bound
uses integrated Hausdorff slicing, not any regularity of the radial set. -/
noncomputable section
namespace ProductFibres.PinCubeDimension

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open ConditionalPowers.Coarea

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Product with any Euclidean factor of nonempty interior adds
exactly the Euclidean dimension, without a measurability or
regularity assumption on the nonempty radial set. -/
theorem dimH_prod_of_interior (s : Set X) (hs : s.Nonempty) {k : ℕ}
    (T : Set (Fin k → ℝ)) (hT : (interior T).Nonempty) :
    dimH (s ×ˢ T) = dimH s+k := by
  have hUp : dimH (s ×ˢ T) ≤ dimH s+k :=
    (dimH_mono (Set.prod_mono (Subset.rfl) (subset_univ T))).trans
      (dimH_prod_real s k)
  obtain ⟨x,hx⟩ := hs
  have hiso : Isometry (fun y : Fin k → ℝ => (x,y)) := by
    apply Isometry.of_dist_eq
    intro y z
    simp only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  have hInc : (fun y : Fin k → ℝ => (x,y)) '' T ⊆ s ×ˢ T := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hx,hy⟩
  have hk : (k:ℝ≥0∞) ≤ dimH (s ×ˢ T) := by
    have mul := dimH_mono hInc
    rw [hiso.dimH_image,Real.dimH_of_nonempty_interior hT] at mul
    simpa only [Module.finrank_pi, Fintype.card_fin] using mul
  apply hUp.antisymm
  apply (ENNReal.le_sub_iff_add_le_right (ENNReal.natCast_ne_top k) hk).mp
  have hF : ∀ y ∈ T, dimH (fibre (s ×ˢ T) Prod.snd y) = dimH s := by
    intro y hy
    have E : fibre (s ×ˢ T) Prod.snd y = (fun x => (x,y)) '' s := by
      ext z
      rcases z with ⟨z,w⟩
      constructor
      · rintro ⟨hz,hz'⟩
        exact ⟨z,hz.1,Prod.ext rfl hz'.symm⟩
      · rintro ⟨x,hx,he⟩
        rw [←he]
        exact ⟨⟨hx,hy⟩,rfl⟩
    have iso : Isometry (fun x : X => (x,y)) := by
      apply Isometry.of_dist_eq
      intro u v
      simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    rw [E,iso.dimH_image]
  let μ : Measure (Fin k → ℝ) := volume.restrict (interior T)
  have hμ : μ ≠ 0 := by
    have hpos' : 0 < volume (interior T) := IsOpen.measure_pos volume isOpen_interior hT
    intro hz
    have hν : μ univ = 0 := by simp [hz]
    exact hpos'.ne' (by simpa only [μ,Measure.restrict_apply_univ] using hν)
  have hConst : (fun _y : Fin k → ℝ => dimH s) ≤ᵐ[μ]
      fun y => dimH (fibre (s ×ˢ T) Prod.snd y) := by
    filter_upwards [ae_restrict_mem (μ:= (volume : Measure (Fin k → ℝ))) isOpen_interior.measurableSet] with y hy
    exact (hF y (interior_subset hy)).ge
  calc
    dimH s = essSup (fun _y : Fin k → ℝ => dimH s) μ := (essSup_const _ hμ).symm
    _ ≤ essSup (fun y => dimH (fibre (s ×ˢ T) Prod.snd y)) μ := essSup_mono_ae hConst
    _ ≤ essSup (fun y => dimH (fibre (s ×ˢ T) Prod.snd y)) volume :=
      essSup_mono_measure (Measure.restrict_le_self.absolutelyContinuous)
    _ ≤ _ := essSup_le_of_ae_le _ (dimH_fibre
      ((LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : X × (Fin k → ℝ) → Fin k → ℝ)).lipschitzOnWith))


/-- An actual product of a radial set and a Euclidean cube embedded
in the source plane gives the dimension and null-pin lower bound of
the sharpness construction. The radius set may be any nonempty
null subset of [1,2], including dimension one. -/
theorem radial_cube_sharpness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (A : Set ℝ) (hA : A.Nonempty)
    (hAn : volume A = 0) (hI : A ⊆ Icc (1:ℝ) 2)
    (T : Set (Fin k → ℝ)) (hT : (interior T).Nonempty)
    (W : Submodule ℝ E) (e : E) (heW : e ∈ W) (he : ‖e‖=1)
    (R : ℝ) (hR : 0 ≤ R) (L : (Fin k → ℝ) → E) {K K' : ℝ≥0}
    (hlip : LipschitzWith K L) (hanti : AntilipschitzWith K' L)
    (hPlane : ∀ u ∈ T, L u ∈ W ∧ inner ℝ (L u) e = 0 ∧ ‖L u‖ ≤ R) :
    let Y := (fun z : ℝ × (Fin k → ℝ) => z.1 • ProductFibres.PinSphere.chart e (L z.2)) '' (A ×ˢ T)
    dimH Y = dimH A + k ∧
      ((Module.finrank ℝ E-Module.finrank ℝ W : ℕ):ℝ≥0∞) ≤
        dimH {p : E | volume ((fun y => dist y p) '' Y) = 0} := by
  let J : ℝ × (Fin k → ℝ) → ℝ × E := fun z => (z.1,L z.2)
  let B := A ×ˢ T
  let S := J '' B
  have hJ1 : LipschitzWith (max 1 K) J := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [J,Prod.dist_eq]
    apply max_le
    · refine (le_max_left (dist x.1 y.1) (dist x.2 y.2)).trans ?_
      exact le_mul_of_one_le_left (le_trans dist_nonneg (le_max_left _ _)) (by exact_mod_cast le_max_left (1:ℝ≥0) K)
    · refine (hlip.dist_le_mul x.2 y.2).trans ?_
      exact mul_le_mul (by exact_mod_cast le_max_right (1:ℝ≥0) K) (le_max_right _ _)
        dist_nonneg (by positivity)
  have hJ2 : AntilipschitzWith (max 1 K') J := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp only [J,Prod.dist_eq]
    apply max_le
    · refine (le_max_left (dist x.1 y.1) (dist (L x.2) (L y.2))).trans ?_
      exact le_mul_of_one_le_left (le_trans dist_nonneg (le_max_left _ _)) (by exact_mod_cast le_max_left (1:ℝ≥0) K')
    · refine (hanti.le_mul_dist x.2 y.2).trans ?_
      exact mul_le_mul (by exact_mod_cast le_max_right (1:ℝ≥0) K') (le_max_right _ _)
        dist_nonneg (by positivity)
  have hDim : dimH S = dimH A+k := by
    rw [←dimH_prod_of_interior A hA T hT]
    exact le_antisymm (hJ1.dimH_image_le B) (hJ2.le_dimH_image B)
  have P := ProductFibres.PinRadialPatch.radial_patch_sharpness W A hAn e heW he R hR S
    (fun z hz => by
      obtain ⟨⟨a,u⟩,hu,rfl⟩ := hz
      obtain ⟨hw,hP,hN⟩ := hPlane u hu.2
      exact ⟨hu.1,hI hu.1,hw,hP,hN⟩)
  simpa only [S,Set.image_image,J,B,hDim,Function.comp_apply] using P

end ProductFibres.PinCubeDimension
