import MultiplicativeConvolutions.EuclideanFineCell
import MultiplicativeConvolutions.EntropyGridGrowth

/-! Only dim(U) bounded additional scalars are needed to reconstruct the
natural grid of an ambient vector given the grid of its projection with
kernel U. All remaining lists have fixed size, uniformly in the plane. -/
noncomputable section
namespace MultiplicativeConvolutions.HiddenPlaneCoordinates
open Set Module
open scoped Classical InnerProductSpace BigOperators
open MultiplicativeConvolutions.EuclideanFineCell
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.FiniteReportEntropy
variable {I W : Type*} [Fintype I] [Fintype W]

def hidden (U : Submodule ℝ (EuclideanSpace ℝ I)) (x : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ (Fin (finrank ℝ U)) := (stdOrthonormalBasis ℝ U).repr (U.orthogonalProjection x)

theorem hidden_norm (U : Submodule ℝ (EuclideanSpace ℝ I)) (x : EuclideanSpace ℝ I) : ‖hidden U x‖≤‖x‖ :=
  ((stdOrthonormalBasis ℝ U).repr.norm_map _).le.trans (U.norm_orthogonalProjection_apply_le x)

theorem hidden_dist (U : Submodule ℝ (EuclideanSpace ℝ I)) (x y : EuclideanSpace ℝ I) :
    ‖x-y‖≤‖hidden U x-hidden U y‖+‖Uᗮ.starProjection x-Uᗮ.starProjection y‖ := by
  have he : ‖hidden U x-hidden U y‖=‖U.starProjection (x-y)‖ := by
    rw [hidden,hidden,←map_sub,←map_sub,LinearIsometryEquiv.norm_map]
    rfl
  rw [he,←map_sub]
  have hh := norm_add_le (U.starProjection (x-y)) (Uᗮ.starProjection (x-y))
  rwa [U.starProjection_add_starProjection_orthogonal] at hh

theorem rough_decode (U : Submodule ℝ (EuclideanSpace ℝ I)) (u : I→ℝ) (K : ℕ) (x y : EuclideanSpace ℝ I)
    (hx : ‖x‖≤(K:ℝ)) (hy : ‖y‖≤(K:ℝ))
    (hq : floorWord K (coords (hidden U x))=floorWord K (coords (hidden U y)))
    (hg : grid 1 u (Uᗮ.starProjection x)=grid 1 u (Uᗮ.starProjection y)) :
    ‖x-y‖≤coordConstant (Fin (finrank ℝ U))+coordConstant I := by
  have hm (z : EuclideanSpace ℝ I) (hz : ‖z‖≤(K:ℝ)) (i : Fin (finrank ℝ U)) :
      (floorWord K (coords (hidden U z)) i).val=⌊coords (hidden U z) i⌋ :=
    clipped_grid_matches K _ (fun j=>abs_le.mp (show |coords (hidden U z) j|≤(K:ℝ) from
      (PiLp.norm_apply_le (hidden U z) j).trans ((hidden_norm U z).trans hz))) i
  have hh : grid 1 0 (hidden U x)=grid 1 0 (hidden U y) := by
    funext i
    have h := congrArg Subtype.val (congrFun hq i)
    rw [hm x hx i,hm y hy i] at h
    simpa only [grid,shiftedIndex,one_mul,Pi.zero_apply,add_zero] using h
  have h₁ := fine_cell_bound 1 zero_lt_one _ _ _ hh
  have h₂ := fine_cell_bound 1 zero_lt_one _ _ _ hg
  simpa only [inv_one,mul_one] using (hidden_dist U x y).trans (add_le_add h₁ h₂)

theorem ambient_list (M : ℕ) (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1)
    (X : W→EuclideanSpace ℝ I) (u : I→ℝ) {G : Type*} (f : W→G)
    (hnear : ∀ w w',f w=f w'→‖X w-X w'‖≤(M:ℝ)) :
    H p (fun w=>grid 1 u (X w))≤H p f+Real.log ((2*(M+1)+1)^(Fintype.card I):ℕ) := by
  let L (g : G) : Finset (I→ℤ) := if h : g∈range f then candidates (M+1) (grid 1 u (X h.choose)) else ∅
  apply H_le_of_list p hp h1 f _ L _ _ _
  · intro w
    have hg : f w∈range f := ⟨w,rfl⟩
    rw [show L (f w)=candidates (M+1) (grid 1 u (X hg.choose)) from dif_pos hg]
    have h := hnear w hg.choose hg.choose_spec.symm
    have hi (i : I) : |1*(coords (X w) i+u i)-1*(coords (X hg.choose) i+u i)|≤(M:ℝ) := by
      have hh := (PiLp.norm_apply_le ((X w)-(X hg.choose)) i).trans h
      change ‖coords (X w) i-coords (X hg.choose) i‖≤_ at hh
      simpa only [one_mul,add_sub_add_right_eq_sub,Real.norm_eq_abs] using hh
    have he (z : EuclideanSpace ℝ I) : gridIndex 1 (fun i=>coords z i+u i)=grid 1 u z := by
      funext i;simp [grid,shiftedIndex,gridIndex]
    have H := gridIndex_mem_candidates 1 _ _ M hi
    rwa [he,he] at H
  · intro g;dsimp only [L];split
    · exact (candidates_card _ _).le
    · simp

theorem hidden_entropy (U : Submodule ℝ (EuclideanSpace ℝ I)) (u v : I→ℝ) (K M : ℕ)
    (hM : coordConstant (Fin (finrank ℝ U))+coordConstant I≤(M:ℝ))
    (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1) (X : W→EuclideanSpace ℝ I) (hX : ∀ w,‖X w‖≤(K:ℝ)) :
    H p (fun w=>grid 1 u (X w))≤H p (fun w=>grid 1 v (Uᗮ.starProjection (X w)))+
       Real.log (Fintype.card (GridWord (Fin (finrank ℝ U)) K))+
       Real.log ((2*(M+1)+1)^(Fintype.card I):ℕ) := by
  let q (w : W) := floorWord K (coords (hidden U (X w)))
  let f (w : W) := grid 1 v (Uᗮ.starProjection (X w))
  have H := ambient_list M p hp h1 X u (fun w=>(q w,f w)) (fun w w' he=>
    (rough_decode U v K (X w) (X w') (hX w) (hX w') (Prod.mk.inj he).1 (Prod.mk.inj he).2).trans hM)
  exact H.trans (add_le_add ((H_pair_extra p hp h1 f q).2) le_rfl)

end MultiplicativeConvolutions.HiddenPlaneCoordinates
