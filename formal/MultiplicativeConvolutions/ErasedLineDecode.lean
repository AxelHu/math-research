import MultiplicativeConvolutions.ReportListComparison
import MultiplicativeConvolutions.TransverseProjectionFamily
import MultiplicativeConvolutions.EntropyGridGrowth

/-! A transverse grid cell and one scalar coordinate of the input determine
a bounded list of original cells. Only this one coordinate grows with depth. -/
noncomputable section
namespace MultiplicativeConvolutions.ErasedLineDecode
open MultiplicativeConvolutions.TransverseProjectionFamily
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.CalendarGridList
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.EntropyGridGrowth
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.FiniteReportEntropy
open scoped Classical BigOperators
variable {J W : Type*} [Fintype J] [Fintype W]

theorem transverse_read (z x : J→ℝ) (j : J) :
    matrixRead (transverse z) x j=x j-z j*((∑ i,z i*x i)/squareMass z) := by
  unfold transverse matrixRead
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · rw [Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _=>by ring

theorem transverse_pivot (z x : J→ℝ) (k : J) (hk : z k≠0) (j : J) :
    let y := matrixRead (transverse z) x
    x j=y j+(z j/z k)*(x k-y k) := by
  intro y
  simp only [y,transverse_read]
  field_simp
  ring

private theorem floor_error (x : ℝ) : |x-(⌊x⌋:ℝ)|≤1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith only [Int.lt_floor_add_one x]

theorem line_grid_entropy (z : J→ℝ) (k : J) (hk : z k≠0)
    (p : W→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1) (X : W→J→ℝ)
    (K M : ℕ) (hK : ∀ w,|X w k|≤(K:ℝ)) (hM : ∀ j,1+2*|z j/z k|≤(M:ℝ)) :
    H p (fun w=>gridIndex 1 (X w)) ≤ H p (fun w=>gridIndex 1 (matrixRead (transverse z) (X w)))+
      Real.log (Fintype.card (GridWord Unit K)) + Real.log ((2*(M+1)+1)^(Fintype.card J):ℕ) := by
  let Y (w : W) := matrixRead (transverse z) (X w)
  let L (w : W) := gridIndex 1 (Y w)
  let q (w : W) := floorWord K (fun _ : Unit=>X w k)
  let center (a : GridWord Unit K × (J→ℤ)) (j : J) :=
    (a.2 j:ℝ)+z j/z k*((a.1 ()).val-(a.2 k:ℝ))
  have hNear (w j) : |X w j-center (q w,L w) j|≤(M:ℝ) := by
    have hq : ((q w) ()).val=⌊X w k⌋ := clipped_grid_matches K _ (fun _=>abs_le.mp (hK w)) ()
    have hL (i : J) : L w i=⌊Y w i⌋ := by simp [L,gridIndex]
    have hX : X w j=Y w j+z j/z k*(X w k-Y w k) := transverse_pivot z (X w) k hk j
    change |X w j-((L w j:ℝ)+z j/z k*((((q w) ()).val:ℝ)-(L w k:ℝ)))|≤_
    rw [hL,hL,hq]
    have he : X w j-((⌊Y w j⌋:ℝ)+z j/z k*((⌊X w k⌋:ℝ)-(⌊Y w k⌋:ℝ)))=
        (Y w j-⌊Y w j⌋)+z j/z k*((X w k-⌊X w k⌋)-(Y w k-⌊Y w k⌋)) := by linarith only [hX]
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hd : |(X w k-⌊X w k⌋)-(Y w k-⌊Y w k⌋)|≤2 := (abs_sub _ _).trans (by linarith only [floor_error (X w k),floor_error (Y w k)])
    exact (add_le_add (floor_error _) (mul_le_mul_of_nonneg_left hd (abs_nonneg _))).trans (by linarith only [hM j])
  have h₀ := H_le_of_list p hp h1 (fun w=>(q w,L w)) (fun w=>gridIndex 1 (X w))
    (fun a=>candidates (M+1) (gridIndex 1 (center a)))
    (fun w=>gridIndex_mem_candidates 1 _ _ M (by simpa only [one_mul] using hNear w))
    ((2*(M+1)+1)^(Fintype.card J)) (fun a=>(candidates_card _ _).le)
  have h₂ := (H_pair_extra p hp h1 L q).2
  exact h₀.trans (add_le_add h₂ le_rfl)

end MultiplicativeConvolutions.ErasedLineDecode
