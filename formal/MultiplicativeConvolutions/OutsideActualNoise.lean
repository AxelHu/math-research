import MultiplicativeConvolutions.GenuineNoiseFourier
/-! The exceptional event used the max norm on row frequencies; the retained Fourier energy uses Euclidean frequency balls. Widen the annulus by the fixed linear equivalence constants before invoking the exceptional-set estimate. -/
noncomputable section
namespace MultiplicativeConvolutions.OutsideActualNoise
open Set MeasureTheory Matrix
open MultiplicativeConvolutions.GenuineNoiseFourier MultiplicativeConvolutions.StateDiagonalEquivalence
open MultiplicativeConvolutions.ActualRenewalState MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.CanonicalSpareDecay MultiplicativeConvolutions.AnnularEventMeasurability
open MultiplicativeConvolutions.BlockLabelMultiplicity MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.ActualDifferentialRows MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.FairCoinFourier MultiplicativeConvolutions.ActualClockRescaling
variable (q : ℕ)
def equiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q=>ℝ)
def lower := (max 1 ‖(equiv q).symm.toContinuousLinearMap‖)⁻¹
def upper := 4*max 1 ‖(equiv q).toContinuousLinearMap‖
theorem lower_pos : 0<lower q := inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
theorem frequency_window (ξ : EuclideanSpace ℝ (Fin q)) {R : ℝ} (h₁ : R≤‖ξ‖) (h₂ : ‖ξ‖≤4*R) :
    lower q*R≤‖fun j=>ξ j‖ ∧ ‖fun j=>ξ j‖≤upper q*R := by
  let T:=equiv q
  let A:=max 1 ‖T.symm.toContinuousLinearMap‖
  let B:=max 1 ‖T.toContinuousLinearMap‖
  have hA : 0<A:=zero_lt_one.trans_le (le_max_left _ _)
  have he : T.symm (T ξ)=ξ:=T.symm_apply_apply _
  have hlo : ‖ξ‖≤A*‖T ξ‖:=calc
    _ = ‖T.symm (T ξ)‖:=congrArg norm he.symm
    _ ≤ _ := (T.symm.toContinuousLinearMap.le_opNorm (T ξ)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
  have hhi : ‖T ξ‖≤B*‖ξ‖:=(T.toContinuousLinearMap.le_opNorm ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
  constructor
  · change A⁻¹*R≤‖T ξ‖;rw [←div_eq_inv_mul];exact (div_le_iff₀ hA).mpr (by simpa only [mul_comm A] using h₁.trans hlo)
  · change ‖T ξ‖≤4*B*R
    calc
      _ ≤ B*(4*R):=hhi.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (le_max_left _ _)))
      _ = _:=by ring
variable {I : Type*} [Fintype I] [DecidableEq I] {m : I→ℕ} [∀ i,NeZero (m i)] {h : ℕ}
theorem outside_noise (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) (hh : 1<h) {a : ℝ} (ha : 0<a)
    (hs : ∀ i j,0<abs (s i j)) (hA : ∀ i j,a≤clockDuration (s i) j) {W : ℝ} (c : State I) (hc : valid W c)
    {K : Set (I→ℝ)} (F : (I→ℝ)→Fin q→ℝ) (x : I→ℝ) (hx : x∈K)
    (ω : Path (fun i=>Fintype.card (Fin h→Fin (m i)))) {R δ : ℝ}
    (hg : (x,ω)∉bad b s u v hh W K F (lower q*R) (upper q*R) (R^(-δ)) c)
    (ξ : EuclideanSpace ℝ (Fin q)) (h₁ : R≤‖ξ‖) (h₂ : ‖ξ‖≤4*R) :
    let cal:=calendarPath (fun i=>observed (s i) (u i) (v i) hh) ω
    ‖NormSquareFourier.charFun ((Measure.pi (fun _ : I=>law fair)).map (projected b s u v hh a (differentialMatrix F x) c cal)) ξ‖≤R^(-δ) := by
  intro cal
  rw [noise_identity b s u v hh ha hs hA _ _ hc]
  apply le_of_not_gt
  intro hbad
  apply hg
  rw [bad,dif_pos hc]
  exact ⟨hx,(fun j=>ξ j),(frequency_window q ξ h₁ h₂).1,(frequency_window q ξ h₁ h₂).2,hbad⟩
end MultiplicativeConvolutions.OutsideActualNoise
