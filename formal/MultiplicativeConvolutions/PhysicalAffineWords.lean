import MultiplicativeConvolutions.UniversalWordPairs
import MultiplicativeConvolutions.EuclideanFineCell
import MultiplicativeConvolutions.AffineInterceptGrid

/-! Every original affine intercept (zero input) fits the candidate list and
its Euclidean radius bound is uniform in the whole admissible clock state,
the calendar, all cuts, and all words. -/
noncomputable section
namespace MultiplicativeConvolutions.PhysicalAffineWords
open Set MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.UniversalWordPairs
open MultiplicativeConvolutions.EuclideanFineCell
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.AffineInterceptGrid
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open scoped Classical BigOperators
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ} [∀ i,NeZero (m i)]
  (C : ∀ i,CodingData (E i) (m i))

theorem intercept_radius {m₀ : ℕ} {E₀ : Set ℝ} (D : CodingData E₀ m₀)
    (k : ℕ) (w : ℕ→Fin m₀) : |wordMap D.S k w 0|≤D.D+2*|D.center| := by
  let f := wordMap D.S k w
  have h₁ := D.diameter_bound _ (prefix_stays D.S k w D.center_mem) _ D.center_mem
  have h₂ := prefix_dist_upper D.S D.β_nonneg D.ratio_bounds k w 0 D.center
  have h₃ := mul_le_of_le_one_left (show 0≤dist (0:ℝ) D.center from dist_nonneg) (pow_le_one₀ (n:=k) D.β_nonneg D.β_lt_one.le)
  have h₄ := (dist_triangle (f 0) (f D.center) D.center).trans (add_le_add (h₂.trans h₃) h₁)
  have h₅ := (dist_triangle (f 0) D.center 0).trans (add_le_add h₄ le_rfl)
  simpa only [Real.dist_eq,sub_zero,zero_sub,abs_neg,f] using
    (h₅.trans_eq (by rw [dist_comm (0:ℝ) D.center];ring :
      dist (0:ℝ) D.center + D.D + dist D.center 0=D.D+2*dist D.center 0))

def X (v : State I) (n : ℝ) {k : I→ℕ} (w : Prefix k (fun i=>Fin (m i))) : EuclideanSpace ℝ I :=
  coords.symm (fun i=>Real.exp n*(v i).2*wordMap (C i).S (k i) (extendCutWord w i) 0)

def wordRadius : ℝ := coordConstant I*∑ i,max ((C i).D+2*|(C i).center|) 0

omit [∀ i,NeZero (m i)] in
theorem radius_nonneg : 0≤wordRadius C := by
  apply mul_nonneg (norm_nonneg _)
  exact Finset.sum_nonneg (fun _ _=>le_max_right _ _)

theorem norm_X (v : State I) (hv : ∀ i,|(v i).2|≤1) (n : ℝ) {k : I→ℕ}
    (w : Prefix k (fun i=>Fin (m i))) : ‖X C v n w‖≤wordRadius C*Real.exp n := by
  let A := ∑ i,max ((C i).D+2*|(C i).center|) 0
  have hA : 0≤A := Finset.sum_nonneg (fun _ _=>le_max_right _ _)
  have hco : ‖coords (X C v n w)‖≤Real.exp n*A := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le hA)).mpr
    intro i
    rw [X,LinearEquiv.apply_symm_apply]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    have hi := (intercept_radius (C i) (k i) (extendCutWord w i)).trans
      ((le_max_left _ _).trans (Finset.single_le_sum (fun j _=>le_max_right ((C j).D+2*|(C j).center|) 0) (Finset.mem_univ i)))
    calc
      _ ≤ (Real.exp n*1)*A := mul_le_mul (mul_le_mul_of_nonneg_left (hv i) (Real.exp_pos _).le)
        hi (abs_nonneg _) (by positivity)
      _ = _ := by ring
  let f := (coords (I:=I)).symm.toLinearMap.toContinuousLinearMap
  have hh := f.le_opNorm (coords (X C v n w))
  change ‖coords.symm (coords (X C v n w))‖≤_ at hh
  rw [LinearEquiv.symm_apply_apply] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left hco (norm_nonneg _)).trans_eq
    (by dsimp [wordRadius,A,f,coordConstant];ring))

theorem grid_X (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) (v : State I) (n a : ℝ)
    (u : I→ℝ) {k : I→ℕ} (w : Prefix k (fun i=>Fin (m i))) :
    grid a u (T (X C v n w))=ShiftedGridCoarseLists.shiftedIndex a u (affineRead (readMatrix T) C v n w) := by
  unfold grid
  apply congrArg (ShiftedGridCoarseLists.shiftedIndex a u)
  have h := LinearMap.congr_fun (linear_readMatrix T)
    (fun i=>(v i).2*wordMap (C i).S (k i) (extendCutWord w i) 0)
  have he : X C v n w = Real.exp n • coords.symm
      (fun i=>(v i).2*wordMap (C i).S (k i) (extendCutWord w i) 0) := by
    rw [←map_smul]
    apply congrArg coords.symm
    funext i;simp [Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [he,map_smul,map_smul]
  funext i
  have hh := congrFun h i
  change matrixRead (readMatrix T) _ i=coords (T _) i at hh
  change Real.exp n*_=Real.exp n*_
  rw [hh];rfl

end MultiplicativeConvolutions.PhysicalAffineWords
