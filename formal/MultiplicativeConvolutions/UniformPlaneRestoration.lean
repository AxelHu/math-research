import MultiplicativeConvolutions.HiddenPlaneCoordinates
import MultiplicativeConvolutions.PhysicalAffineWords
import MultiplicativeConvolutions.RandomAffineReadout
import MultiplicativeConvolutions.IntegratedAffinePrefix

/-! Restoring the erased plane coordinates costs d*n+O(1) for the true affine
word entropy; the constant is uniform over all planes including dimension 0. -/
noncomputable section
namespace MultiplicativeConvolutions.UniformPlaneRestoration
open MeasureTheory Filter Module
open scoped Classical BigOperators InnerProductSpace
open MultiplicativeConvolutions.HiddenPlaneCoordinates
open MultiplicativeConvolutions.PhysicalAffineWords
open MultiplicativeConvolutions.EuclideanFineCell
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.ReportListComparison
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.EntropyGridGrowth
open MultiplicativeConvolutions.AffinePrefixReport
open MultiplicativeConvolutions.AffineInterceptGrid
open MultiplicativeConvolutions.IntegratedAffinePrefix
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.RandomAffineReadout
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ} [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i))

def geomBudget (I : Type*) [Fintype I] :=
  ∑ d ∈ Finset.range (Fintype.card I+1),⌈coordConstant (Fin d)+coordConstant I⌉₊

theorem geomBudget_valid (U : Submodule ℝ (EuclideanSpace ℝ I)) :
    coordConstant (Fin (finrank ℝ U))+coordConstant I≤(geomBudget I:ℝ) := by
  have hd : finrank ℝ U≤Fintype.card I := U.finrank_le.trans_eq finrank_euclideanSpace
  apply (Nat.le_ceil _).trans
  exact_mod_cast Finset.single_le_sum (f:=fun d=>⌈coordConstant (Fin d)+coordConstant I⌉₊)
    (fun k _=>Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

def restoreCost : ℝ :=
  (Fintype.card I:ℝ)*Real.log (4*(⌈wordRadius C⌉₊:ℝ)+3)+Real.log ((2*(geomBudget I+1)+1)^(Fintype.card I):ℕ)

private theorem log_card_congr {T : Type*} (i j : Fintype T) : Real.log ((@Fintype.card T i):ℝ)=Real.log ((@Fintype.card T j):ℝ) := by rw [Subsingleton.elim i j]

theorem physical_restore (U : Submodule ℝ (EuclideanSpace ℝ I)) (n : ℝ) (hn : 0≤n)
    (v : State I) (hv : ∀ i,|(v i).2|≤1) {k : I→ℕ}
    (p : Prefix k (fun i=>Fin (m i))→ℝ) (hp : ∀ w,0≤p w) (h1 : ∑ w,p w=1) (u₀ u₁ : I→ℝ) :
    H p (fun w=>grid 1 u₀ (X C v n w))≤H p (fun w=>grid 1 u₁ (Uᗮ.starProjection (X C v n w)))+
        (finrank ℝ U:ℝ)*n+restoreCost C := by
  let B := ⌈wordRadius C⌉₊
  have hR (w : Prefix k (fun i=>Fin (m i))) : ‖X C v n w‖≤(radius B n:ℝ) := by
    apply (norm_X C v hv n w).trans
    apply le_trans _ (radius_bound B n)
    have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil (wordRadius C)) (Real.exp_pos n).le
    nlinarith only [hh,mul_nonneg (Real.exp_pos n).le (Nat.cast_nonneg B : 0≤(B:ℝ))]
  have h := hidden_entropy U u₀ u₁ (radius B n) (geomBudget I) (geomBudget_valid U) p hp h1 (X C v n) hR
  have hL := log_grid_growth (Fin (finrank ℝ U)) B hn
  simp only [logGridSize,Fintype.card_fin] at hL
  have hd : finrank ℝ U≤Fintype.card I := U.finrank_le.trans_eq finrank_euclideanSpace
  have hg : (finrank ℝ U:ℝ)*Real.log (4*(B:ℝ)+3)≤(Fintype.card I:ℝ)*Real.log (4*(B:ℝ)+3) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) B]))
  apply h.trans
  apply (add_le_add (add_le_add le_rfl ((log_card_congr _ _).le.trans hL)) le_rfl).trans
  rw [mul_add]
  dsimp only [restoreCost,B] at *
  linarith only [hg]

end MultiplicativeConvolutions.UniformPlaneRestoration
