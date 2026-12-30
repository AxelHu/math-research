module

public import PriceHull.Recover
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Relative coordinates

The interior condition used for the comparison proof can always be
met on the span of differences. Collinear and repeated sites are allowed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull
open Set

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (x : I → E) (i : I)

def directions : Submodule ℝ E := Submodule.span ℝ (range (fun j => x j - x i))

def coordinates (j : I) : directions x i :=
  ⟨x j - x i, Submodule.subset_span (mem_range_self _)⟩

theorem coordinates_span :
    Submodule.span ℝ (range (coordinates x i)) = ⊤ := by
  let S := directions x i
  apply Submodule.map_injective_of_injective S.subtype_injective
  rw [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype]
  rfl

theorem coordinates_interior [FiniteDimensional ℝ E] :
    (interior (hull (coordinates x i))).Nonempty := by
  have ha : (0 : directions x i) ∈ affineSpan ℝ (range (coordinates x i)) := by
    apply subset_affineSpan ℝ _
    exact ⟨i,Subtype.ext (sub_self _)⟩
  apply (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [affineSpan_convexHull, affineSpan_eq_span_of_zero_mem ha, coordinates_span]
  simp

def restore : directions x i →ᵃ[ℝ] E :=
  AffineMap.const ℝ _ (x i) + (directions x i).subtype.toAffineMap

theorem restore_isometry : Isometry (restore x i) := by
  intro y z
  rw [edist_dist, edist_dist]
  congr 1
  change dist (x i + y.val) (x i + z.val) = dist y z
  rw [dist_add_left]
  rfl

theorem restore_coords : restore x i ∘ coordinates x i = x := by
  funext j
  change x i + (x j - x i) = x j
  abel

theorem restore_hull :
    restore x i '' hull (coordinates x i) = hull x := by
  rw [hull, AffineMap.image_convexHull, ← range_comp, restore_coords]
  rfl

end PhasePrices.Hull
