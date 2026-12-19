import ConditionalPowers.StoppedAffineProduct
import ConditionalPowers.StoppedActiveCells
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ConditionalPowers.StoppedFrameBounds
open StoppedAffineProduct StoppedActiveCells
open ClockFrames ClockComposition OrdinaryStop TransferStops PrefixSimilarity PhysicalSimilarityCriterion
  BernoulliPrepend StoppedProductMixture StoppedDoubleDeletion
variable {I : Type*} [Fintype I] [DecidableEq I] {A : I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  {T : I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)]


omit [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,MeasurableSingletonClass (A i)] [∀ i,MeasurableSpace (A i)]
  [∀ i,BorelSpace (T i)] [∀ i,MeasurableSpace (T i)] in
/-- At an actual stop only the overshoot remains in the normalized frame.
Imaginary padded words need not have this bound; their mass is never used. -/
theorem contracting (L : ∀ i,A i→T i→L[ℝ] T i) (d : ∀ i,A i→ℝ)
    (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (M : ℝ) (hM : 0<M) (N : I→ℕ) (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) (z : Addr A) (x : ∀ i,T i) :
    let W := read d (fun _=>Real.log M) N hN pad
    ‖frame L M N pad (W z) x‖≤‖x‖ := by
  intro W
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  let w := W z i
  let n := w.1.val
  let y := complete N pad (W z) i
  have he : elapsed (d i) y n=elapsed (d i) (z i) n := elapsed_eq_prefix _ _ _ _ (realized_word_agrees _ _ _ _ _ _)
  have hs : Real.log M≤elapsed (d i) y n := he.symm ▸ cutIndex_hits (d i) (Real.log M) (N i) (hN i) (z i)
  have hc : M*Real.exp (-elapsed (d i) y n)≤1 := by
    calc
      _ = Real.exp (Real.log M-elapsed (d i) y n) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hM]
      _ ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hs)
  change ‖M • wordLinear (L i) n y (x i)‖≤‖x‖
  rw [norm_smul_of_nonneg hM.le,wordLinear_exact_scale (L i) (d i) (hL i),←mul_assoc]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (norm_le_pi_norm x i)

omit [∀ i,BorelSpace (T i)] [∀ i,MeasurableSpace (T i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem active_contracting (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (M : ℝ) (hM : 0<M) (N : I→ℕ) (hN : ∀ i x,Real.log M≤elapsed (d i) x (N i))
    (pad : ∀ i,A i) {C : Type*} [DecidableEq C] (lab : Words A N→C) (h : Words A N→ℝ)
    (hh : ∀ w,0≤h w) (c : C) (w : active lab h c) :
    let W := read d (fun _=>Real.log M) N hN pad
    h w≤(addressLaw p).real (W ⁻¹' {w.val}) →
    ∀ x,‖frame L M N pad w.val x‖≤‖x‖ := by
  intro W hpos x
  have h' : 0<h w := lt_of_le_of_ne (hh _) (Ne.symm (mem.mp w.property).2)
  have hn : (W ⁻¹' {w.val}).Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty.mp hno] at hpos
    simpa using h'.trans_le hpos
  obtain ⟨z,hz⟩ := hn
  have he : W z=w.val := hz
  rw [←he]
  exact contracting L d hL M hM N hN pad z x

#print axioms contracting
#print axioms active_contracting
end ConditionalPowers.StoppedFrameBounds
