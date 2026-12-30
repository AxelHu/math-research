module
public import PriceTriangle.Euclidean
public import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Noncollinearity and the unrestricted minimum in the plane
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open MeasureTheory

theorem exposure_le (a b c s : ℝ) :
    exposure a b c s ≤ (|s-b| + |s-c| - |b-c|)/2 := by
  rw [← exposure_inside (min_le_left s (min b c)) (le_max_left s (max b c))]
  unfold exposure
  rw [max_self,min_self]
  exact add_le_add (max_le_max le_rfl (sub_le_sub_left (le_max_right _ _) _))
    (max_le_max le_rfl (sub_le_sub_right (min_le_right _ _) _))

theorem charge_le_excess (a b c s : ℝ) : charge a b c s ≤ excess a b c s := by
  unfold charge excess
  linarith only [exposure_le a b c s,exposure_le b c a s,exposure_le c a b s]

theorem Projection.fermat_le {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    (A B C : Projection μ) {u v w : ℝ} (h : u+v+w=1) :
    A.fermat B C ≤ A.distanceGap B C u v w := by
  have hs := (A.affine B C u v w).integrable
  have hc := charge_floor A.integrable B.integrable C.integrable _
    (A.minimizes_fermat B C).2 h
  rw [Projection.distanceGap,← integral_excess A.integrable B.integrable C.integrable hs]
  refine hc.trans ?_
  change lines μ _ _ _ _ + lines μ _ _ _ _ + lines μ _ _ _ _ ≤ _
  rw [← integral_charge A.integrable B.integrable C.integrable
    (integrable_site A.integrable B.integrable C.integrable u v w)]
  exact integral_mono (integrable_charge A.integrable B.integrable C.integrable hs)
    (integrable_excess A.integrable B.integrable C.integrable hs)
    (fun _ => charge_le_excess _ _ _ _)

namespace Euclidean

/-- Oriented double area. -/
def area (A B C : ℂ) : ℝ :=
  (A-C).re * (B-C).im - (A-C).im * (B-C).re

/-- No restriction on the site in the noncollinear case. -/
theorem all_sites {A B C : ℂ} (hn : area A B C ≠ 0) (Z : ℂ) :
    ∃ u v w : ℝ, u+v+w=1 ∧ Z = u • A + v • B + w • C := by
  refine ⟨area Z B C / area A B C,area A Z C / area A B C,area A B Z / area A B C,?_,?_⟩
  · rw [← add_div,← add_div,div_eq_iff hn,one_mul]
    simp only [area,Complex.sub_re,Complex.sub_im]
    ring
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,div_mul_eq_mul_div,← add_div] <;>
    rw [eq_div_iff hn] <;>
    simp only [area,Complex.sub_re,Complex.sub_im] <;> ring

theorem area_zero_of_tight {A B Z : ℂ} (h : dist A Z + dist Z B = dist A B) :
    area A B Z = 0 := by
  have hr : SameRay ℝ (A-Z) (Z-B) := by
    rw [sameRay_iff_norm_add,sub_add_sub_cancel]
    simpa only [dist_eq_norm] using h.symm
  obtain ⟨v,x,y,_,_,_,ha,hb⟩ := hr.exists_eq_smul
  rw [area,ha,← neg_sub Z B,hb]
  simp only [Complex.neg_re,Complex.neg_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

/-- Equality in all three triangle inequalities would split the
oriented area into three zero summands. -/
theorem excessAt_pos {A B C : ℂ} (hn : area A B C ≠ 0) (Z : ℂ) :
    0 < excessAt A B C Z := by
  by_contra! he
  apply hn
  unfold excessAt at he
  have h₁ := dist_triangle A Z B
  have h₂ := dist_triangle B Z C
  have h₃ := dist_triangle C Z A
  rw [dist_comm Z A,dist_comm Z B,dist_comm Z C] at he
  rw [dist_comm Z B] at h₁
  rw [dist_comm Z C] at h₂
  rw [dist_comm Z A] at h₃
  have ht : area A B C = area A B Z + area B C Z + area C A Z := by
    simp only [area,Complex.sub_re,Complex.sub_im]
    ring
  rw [ht,area_zero_of_tight (A := A) (B := B) (Z := Z) (by rw [dist_comm Z B]; linarith),
    area_zero_of_tight (A := B) (B := C) (Z := Z) (by rw [dist_comm Z C]; linarith),
    area_zero_of_tight (A := C) (B := A) (Z := Z) (by rw [dist_comm Z A]; linarith)]
  simp

end Euclidean
end PhasePrices.Triangle
