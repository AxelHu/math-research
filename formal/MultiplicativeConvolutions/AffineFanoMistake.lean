import MultiplicativeConvolutions.FinitePredictionFano

/-! A tunable affine Fano bound, so no measurability of a chosen
predictor is needed when one later averages its pointwise bound. -/
noncomputable section
namespace MultiplicativeConvolutions.AffineFanoMistake
open Set
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyCapacity
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FinitePredictionFano
open scoped Classical BigOperators

theorem log_price (p r : ℝ) (hp : 0≤p) (hr : 0<r) :
    entropyTerm p≤ -p*Real.log r+r-p := by
  have h := entropyTerm_le_log_capacity (C:=r⁻¹) hp (inv_pos.mpr hr)
  rw [Real.log_inv,one_div,inv_inv] at h
  linarith

variable {B A : Type*} [Fintype B] [Fintype A]

def errorMass (j : B→A→ℝ) (f : B→A) : ℝ := ∑ b,∑ a,if a≠f b then j b a else 0

omit [Fintype B] in
theorem weighted_error_row (j : B→A→ℝ) (f : B→A) (hj : ∀ b a,0≤j b a) (b : B) (u : Bool) :
    marginal j b*marginal (errorJoint (FiniteEntropyChain.cond j b) (f b)) u =
      ∑ a,if u=decide (a≠f b) then j b a else 0 := by
  unfold marginal errorJoint
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · change marginal j b*FiniteEntropyChain.cond j b a=j b a
    rcases (marginal_nonneg j hj b).eq_or_lt with hz|hp
    · have h := (marginal_ge j hj b a).trans_eq hz.symm
      simp [←hz,le_antisymm h (hj b a)]
    · unfold FiniteEntropyChain.cond
      field_simp
  · exact mul_zero _

theorem conditional_fano_affine (j : B→A→ℝ) (f : B→A) (hj : ∀ b a,0≤j b a)
    (h1 : ∑ b,marginal j b=1) (r : ℝ) (hr : 0<r) (hr' : r<1) :
    conditionalEntropy j ≤ -Real.log (1-r)+errorMass j f*(Real.log (Fintype.card A)-Real.log r) := by
  let q (u : Bool) := ∑ b,marginal j b*marginal (errorJoint (FiniteEntropyChain.cond j b) (f b)) u
  have hq (u : Bool) : q u=∑ b,∑ a,if u=decide (a≠f b) then j b a else 0 :=
    Finset.sum_congr rfl fun b _=>weighted_error_row j f hj b u
  have hqT : q true=errorMass j f := by simp [hq,errorMass]
  have hqN (u : Bool) : 0≤q u := by
    rw [hq]
    exact Finset.sum_nonneg fun b _=>Finset.sum_nonneg fun a _=>by split <;> first | exact hj _ _ | exact le_rfl
  have hq1 : q false+q true=1 := by
    rw [hq,hq,←Finset.sum_add_distrib,←h1]
    apply Finset.sum_congr rfl
    intro b _
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _=>by by_cases h : a=f b <;> simp [h]
  have hFan := finite_conditional_prediction_fano j f hj h1
  change conditionalEntropy j≤entropy q+q true*Real.log (Fintype.card A) at hFan
  rw [entropy,Fintype.sum_bool] at hFan
  have h0 := log_price (q false) (1-r) (hqN _) (sub_pos.mpr hr')
  have hT := log_price (q true) r (hqN _) hr
  have hf₀ := Real.log_nonpos (sub_nonneg.mpr hr'.le) (by linarith : 1-r≤1)
  rw [←hqT]
  nlinarith only [hFan,h0,hT,hq1,mul_nonpos_of_nonneg_of_nonpos (hqN true) hf₀,
    congrArg (· * Real.log (1-r)) hq1]

end MultiplicativeConvolutions.AffineFanoMistake
