module
public import PriceTriangle.Fermat

/-!
# The excess as an L¹ distance

For every direction measure the excess is the L¹ distance from
the pointwise median function to the whole affine plane of projected
sites. A closest function belongs to the convex hull. This gives a
criterion for vanishing in anisotropic and discrete geometries.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open MeasureTheory

def middle (a b c : ℝ) : ℝ := a+b+c - min a (min b c) - max a (max b c)

theorem middle_swap (a b c : ℝ) : middle a b c = middle b a c := by
  rw [middle,middle,min_left_comm a b,max_left_comm a b,add_comm a b]

theorem middle_rotate (a b c : ℝ) : middle a b c = middle c a b := by
  rw [middle,middle,← min_assoc,min_comm _ c,← max_assoc,max_comm _ c]
  ring

theorem middle_sorted {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (s : ℝ) :
    charge a b c s ≤ |s - middle a b c| ∧
      (min a (min b c) ≤ s → s ≤ max a (max b c) → excess a b c s = |s - middle a b c|) := by
  have hm : middle a b c = b := by
    rw [middle,min_eq_left hbc,min_eq_left hab,max_eq_right hbc,max_eq_right (hab.trans hbc)]
    ring
  rw [hm,min_eq_left hbc,min_eq_left hab,max_eq_right hbc,max_eq_right (hab.trans hbc)]
  refine ⟨?_,fun ha hc => excess_sorted hab hbc ha hc⟩
  rw [charge_sorted hab hbc]
  rcases le_total s b with hs | hs
  · rw [max_eq_left (sub_nonpos.mpr ((min_le_right c s).trans hs)),add_zero,
      abs_of_nonpos (sub_nonpos.mpr hs)]
    exact max_le (by linarith) (by linarith [le_max_right a s])
  rw [max_eq_left (sub_nonpos.mpr (hs.trans (le_max_right a s))),zero_add,
    abs_of_nonneg (sub_nonneg.mpr hs)]
  exact max_le (sub_nonneg.mpr hs) (sub_le_sub_right (min_le_right c s) b)

theorem middle_bounds (a b c s : ℝ) :
    charge a b c s ≤ |s - middle a b c| ∧
      (min a (min b c) ≤ s → s ≤ max a (max b c) → excess a b c s = |s - middle a b c|) := by
  wlog hab : a ≤ b generalizing a b
  · rw [charge_swap,middle_swap,excess_swap,min_left_comm a b,max_left_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases le_total b c with hbc | hcb
  · exact middle_sorted hab hbc s
  rw [charge_rotate,middle_rotate,excess_rotate,← min_assoc,min_comm _ c,← max_assoc,max_comm _ c]
  rcases le_total c a with hca | hac
  · exact middle_sorted hca hab s
  rw [charge_swap,middle_swap,excess_swap,min_left_comm c a,max_left_comm c a]
  exact middle_sorted hac hcb s

namespace Projection
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} (A B C : Projection μ)

def median : Projection μ where
  val θ := middle (A.val θ) (B.val θ) (C.val θ)
  measurable := (((A.measurable.add B.measurable).add C.measurable).sub
    (A.measurable.inf (B.measurable.inf C.measurable))).sub
      (A.measurable.sup (B.measurable.sup C.measurable))
  integrable := (((A.integrable.add B.integrable).add C.integrable).sub
    (A.integrable.inf (B.integrable.inf C.integrable))).sub
      (A.integrable.sup (B.integrable.sup C.integrable))

theorem median_convex {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z=1) :
    A.distanceGap B C x y z =
      length μ (A.affine B C x y z).val (A.median B C).val := by
  rw [distanceGap,← integral_excess A.integrable B.integrable C.integrable
    (A.affine B C x y z).integrable]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun θ => ?_
  have h := convex_bounds (a := A.val θ) (b := B.val θ) (c := C.val θ) hx hy hz hs
  exact (middle_bounds _ _ _ _).2 h.1 h.2

theorem median_affine {x y z : ℝ} (hs : x+y+z=1) :
    A.fermat B C ≤ length μ (A.affine B C x y z).val (A.median B C).val := by
  have h := charge_floor A.integrable B.integrable C.integrable _
    (A.minimizes_fermat B C).2 hs
  dsimp only at h
  rw [← integral_charge A.integrable B.integrable C.integrable
    (integrable_site A.integrable B.integrable C.integrable x y z)] at h
  refine h.trans (integral_mono (integrable_charge A.integrable B.integrable C.integrable
    (A.affine B C x y z).integrable) ((A.affine B C x y z).integrable.sub
      (A.median B C).integrable).abs ?_)
  exact fun θ => (middle_bounds _ _ _ _).1

theorem fermat_nonneg : 0 ≤ A.fermat B C := by
  obtain ⟨x,y,z,hx,hy,hz,hs,he⟩ := (A.minimizes_fermat B C).1
  rw [← he,median_convex A B C hx hy hz hs]
  exact integral_nonneg fun _ => abs_nonneg _

/-- Vanishing is equivalent to a common affine site realizing the
pointwise median in almost every direction. -/
theorem fermat_zero :
    A.fermat B C = 0 ↔ ∃ x y z : ℝ, x+y+z=1 ∧
      (A.affine B C x y z).val =ᵐ[μ] (A.median B C).val := by
  constructor
  · intro he
    obtain ⟨x,y,z,hx,hy,hz,hs,hm⟩ := (A.minimizes_fermat B C).1
    refine ⟨x,y,z,hs,?_⟩
    rw [median_convex A B C hx hy hz hs,he] at hm
    let F := fun θ => |(A.affine B C x y z).val θ - (A.median B C).val θ|
    have hi : Integrable F μ :=
      ((A.affine B C x y z).integrable.sub (A.median B C).integrable).abs
    have hf : F =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hm
    exact hf.mono fun _ h => sub_eq_zero.mp (abs_eq_zero.mp h)
  rintro ⟨x,y,z,hs,hm⟩
  apply le_antisymm _ (A.fermat_nonneg B C)
  apply (A.median_affine B C hs).trans
  apply le_of_eq
  apply integral_eq_zero_of_ae
  exact hm.mono fun _ h => abs_eq_zero.mpr (sub_eq_zero.mpr h)

end Projection
end PhasePrices.Triangle
