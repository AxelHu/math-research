import MultiplicativeConvolutions.CoordinateProjectionParameters
import MultiplicativeConvolutions.ReportListComparison
import MultiplicativeConvolutions.ShiftedGridCoarseLists

/-! A fine shifted cell bounds actual Euclidean displacement. Coincidence to
within Euclidean distance one implies a dimension-only finite list of
natural grid labels, uniformly in the two independent origins. -/
noncomputable section
namespace MultiplicativeConvolutions.EuclideanFineCell
open Set
open scoped Classical
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ReportListComparison
variable {I W : Type*} [Fintype I]

def grid (a : ℝ) (u : I→ℝ) (x : EuclideanSpace ℝ I) := shiftedIndex a u (coords x)
def coordConstant (I : Type*) [Fintype I] : ℝ := ‖(coords (I:=I)).symm.toLinearMap.toContinuousLinearMap‖

theorem fine_cell_bound (a : ℝ) (ha : 0<a) (u : I→ℝ) (x y : EuclideanSpace ℝ I)
    (hxy : grid a u x=grid a u y) : ‖x-y‖≤coordConstant I*a⁻¹ := by
  have hu : ‖coords (x-y)‖≤a⁻¹ := by
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr ha.le)).mpr
    intro i
    have hh := same_cell_implies_bound u (coords x) (coords y) hxy i
    rw [←mul_sub,abs_mul,abs_of_pos ha] at hh
    have h₁ := (le_div_iff₀ ha).mpr (show |coords x i-coords y i| *a≤1 from by linarith only [hh])
    simpa only [map_sub,Pi.sub_apply,Real.norm_eq_abs,one_div] using h₁
  let f := (coords (I:=I)).symm.toLinearMap.toContinuousLinearMap
  have h := f.le_opNorm (coords (x-y))
  change ‖coords.symm (coords (x-y))‖≤_ at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

theorem unit_grid_close (u : I→ℝ) (x y : EuclideanSpace ℝ I) (h : ‖x-y‖≤1) :
    grid 1 u x∈candidates 2 (grid 1 u y) := by
  have hi (i : I) : |1*(coords x i+u i)-1*(coords y i+u i)|≤(1:ℕ) := by
    have H := (PiLp.norm_apply_le (x-y) i).trans h
    change ‖coords x i-coords y i‖≤1 at H
    simpa only [one_mul,add_sub_add_right_eq_sub,Nat.cast_one,Real.norm_eq_abs] using H
  have he (z : EuclideanSpace ℝ I) : gridIndex 1 (fun i=>coords z i+u i)=grid 1 u z := by
    funext i;simp [grid,shiftedIndex,gridIndex]
  have H := gridIndex_mem_candidates 1 (fun i=>coords x i+u i) (fun i=>coords y i+u i) 1 hi
  rwa [he x,he y] at H

theorem decoded_entropy [Fintype W] {G : Type*} (f : W→G) (Z : W→EuclideanSpace ℝ I) (u : I→ℝ)
    (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1)
    (h : ∀ w w',f w=f w'→‖Z w-Z w'‖≤1) :
    H p (fun w=>grid 1 u (Z w))≤H p f+Real.log (5^(Fintype.card I):ℕ) := by
  let L (g : G) : Finset (I→ℤ) := if hg : g∈range f then candidates 2 (grid 1 u (Z hg.choose)) else ∅
  apply H_le_of_list p hp h1 f _ L _ _ _
  · intro w
    have hg : f w∈range f := ⟨w,rfl⟩
    rw [show L (f w)=candidates 2 (grid 1 u (Z hg.choose)) from dif_pos hg]
    exact unit_grid_close u _ _ (h w hg.choose hg.choose_spec.symm)
  · intro g
    dsimp only [L]
    split
    · exact (candidates_card 2 _).le
    · simp

end MultiplicativeConvolutions.EuclideanFineCell
