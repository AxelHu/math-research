import MultiplicativeConvolutions.CalendarSubtypeProducts
import MultiplicativeConvolutions.IdentityFullPrefixEntropy

/-! Exact splitting of a linear readout of centered coded coordinates and honest support radii of the two independent path bundles. -/
noncomputable section
namespace MultiplicativeConvolutions.ArmReadoutSplitting
open MeasureTheory Set
open MultiplicativeConvolutions.CompactSubsystemCoding MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open scoped Classical
variable {I J : Type*} [Fintype I] {E : I→Set ℝ} {m : I→ℕ}
abbrev Bundle (m : I→ℕ):=(i : I)→ℕ→Fin (m i)
def arm (C : ∀ i,CodingData (E i) (m i)) (s : State I) (w : Bundle m) (i : I):=
  (s i).2*((C i).code (w i)-(C i).center)
omit [Fintype I] in
theorem measurable_arm (C : ∀ i,CodingData (E i) (m i)) (s : State I) : Measurable (arm C s):=
  measurable_pi_lambda _ (fun i=>measurable_const.mul (((C i).code_measurable.comp (measurable_pi_apply i)).sub_const _))
omit [Fintype I] in
theorem abs_arm (C : ∀ i,CodingData (E i) (m i)) (s : State I) (hs : ∀ i,|(s i).2|≤1) (w : Bundle m) (i : I) :
    |arm C s w i|≤(C i).D:=by
  unfold arm
  rw [abs_mul]
  have h:=(C i).diameter_bound _ ((C i).code_mem (w i)) _ (C i).center_mem
  exact (mul_le_mul_of_nonneg_right (hs i) (abs_nonneg _)).trans (by simpa only [one_mul,Real.dist_eq] using h)
def matrixPart (P : J→I→ℝ) (p : I→Prop) (j : J) (i : Subtype p):=P j i
theorem split_sum (P : J→I→ℝ) (p : I→Prop) (w : I→ℝ) (j : J) :
    matrixRead P w j=matrixRead (matrixPart P p) (fun i=>w i) j+
    matrixRead (matrixPart P (fun i=>¬p i)) (fun i=>w i) j:=(Fintype.sum_subtype_add_sum_subtype p (fun i=>P j i*w i)).symm
theorem separate_bound (P : J→I→ℝ) (p : I→Prop) (C : ∀ i,CodingData (E i) (m i))
    (s : State I) (hs : ∀ i,|(s i).2|≤1) (w : Bundle (fun i : Subtype p=>m i)) (v : Bundle (fun i : {i // ¬p i}=>m i)) (j : J) :
    |matrixRead (matrixPart P p) (arm (fun i=>C i.val) (fun i=>s i.val) w) j+
    matrixRead (matrixPart P (fun i=>¬p i)) (arm (fun i=>C i.val) (fun i=>s i.val) v) j|≤diameterBudget P C j:=by
  apply (abs_add_le _ _).trans
  unfold diameterBudget
  rw [←Fintype.sum_subtype_add_sum_subtype p (fun i=>abs (P j i)*(C i).D)]
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum (fun i _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_left (abs_arm _ _ (fun i=>hs i.val) w i) (abs_nonneg _))
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum (fun i _=>by rw [abs_mul];exact mul_le_mul_of_nonneg_left (abs_arm _ _ (fun i=>hs i.val) v i) (abs_nonneg _))
theorem radius_mul {z : ℝ} {B : ℕ} (hz : |z|≤(B:ℝ)) (t : ℝ) : |Real.exp t*z|≤(radius B t:ℝ):=by
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans
  exact (show Real.exp t*(B:ℝ)≤2*Real.exp t*(B:ℝ) by nlinarith only [mul_nonneg (Real.exp_pos t).le (Nat.cast_nonneg (α:=ℝ) B)]).trans (radius_bound B t)
end MultiplicativeConvolutions.ArmReadoutSplitting
