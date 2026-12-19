import MultiplicativeConvolutions.OriginalGridEntropy
import MultiplicativeConvolutions.IdentityMatrixBudget
import MultiplicativeConvolutions.DiagonalGridPrice

/-! Removing the uniformly invertible compact physical state (and the
centering at the physical origins) costs a bounded number of bits. -/
noncomputable section
namespace MultiplicativeConvolutions.RawPhysicalGridGap
open Set Filter MeasureTheory
open MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.IdentityMatrixBudget
open MultiplicativeConvolutions.IdentityFullPrefixEntropy
open MultiplicativeConvolutions.DiagonalGridPrice
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} {E : I→Set ℝ}

theorem raw_to_physical (C : ∀ i,CodingData (E i) (m i)) (Q : Measure (Letters m))
    [IsProbabilityMeasure Q] (v₀ : State I) (D : ℕ) (hv : ∀ i,|(v₀ i).2|≤1)
    (hd : ∀ i,1≤(D:ℝ)*|(v₀ i).2|) (B : ℕ) (hB : ∀ i,(C i).D+|(C i).center|≤B) (t : ℝ) :
    obsEntropy Q (fun x=>floorWord (radius B t) (fun i=>Real.exp t*rawVec C x i))≤
      obsEntropy Q (fun x=>floorWord (radius B t) (fun i=>Real.exp t*obs (idMatrix I) C v₀ x i))+
        Real.log ((2*(D+1)+1)^(Fintype.card I):ℕ) := by
  have bound {z : ℝ} (hz : |z|≤B) : |Real.exp t*z|≤radius B t := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp t*(B:ℝ) := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ ≤ 2*Real.exp t*(B:ℝ) := by nlinarith only [mul_nonneg (Real.exp_pos t).le (Nat.cast_nonneg (α:=ℝ) B)]
      _ ≤ _ := radius_bound B t
  have hK (x : Letters m) (i : I) : |Real.exp t*rawVec C x i|≤radius B t := by
    apply bound
    have hc := (C i).diameter_bound _ ((C i).code_mem (fun j=>x (i,j))) _ (C i).center_mem
    rw [Real.dist_eq] at hc
    calc
      |rawVec C x i| = |rawVec C x i-(C i).center+(C i).center| := by rw [sub_add_cancel]
      _ ≤ |rawVec C x i-(C i).center|+|(C i).center| := abs_add_le _ _
      _ ≤ _ := (add_le_add hc (le_refl |(C i).center|)).trans (hB i)
  have hL (x : Letters m) (i : I) : |Real.exp t*obs (idMatrix I) C v₀ x i|≤radius B t := by
    apply bound
    refine (readout_bound _ C v₀ hv x i).trans ?_
    rw [id_budget]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hB i)
  have H := input_grid_le_diagonal Q (rawVec C) (rawVec_measurable C) (fun i=>(v₀ i).2) (fun i=>(C i).center)
    D hd (Real.exp t) (radius B t) (radius B t) (Eventually.of_forall hK)
    (Eventually.of_forall fun x i=>by simpa only [obs,read_id,centeredObserved,rawVec] using hL x i)
  simpa only [obs,read_id,centeredObserved,rawVec] using H
end MultiplicativeConvolutions.RawPhysicalGridGap
