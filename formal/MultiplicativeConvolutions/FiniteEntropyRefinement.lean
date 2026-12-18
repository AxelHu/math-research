import MultiplicativeConvolutions.FiniteEntropyConditioning

/-! Three genuine finite observations: estimating the fine information
after also conditioning on a prefix costs only the two coarse-list
ambiguities in the entropy superadditivity argument. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteEntropyRefinement
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteEntropyCapacity
open scoped Classical BigOperators
variable {A B W : Type*} [Fintype A] [Fintype B] [Fintype W]

theorem conditionalEntropy_chain (j : W→A→B→ℝ) (hj : ∀ w a b,0≤j w a b) :
    conditionalEntropy (fun w (ab : A×B) => j w ab.1 ab.2)=
      conditionalEntropy (fun w a=>marginal (j w) a) +
        conditionalEntropy (fun (wa : W×A) b=>j wa.1 wa.2 b) := by
  let L := fun w : W=>total (j w)
  have hmass (w : W) : marginal (fun w (ab : A×B)=>j w ab.1 ab.2) w=L w := by
    change (∑ ab : A×B,j w ab.1 ab.2)=∑ a,∑ b,j w a b
    rw [Fintype.sum_prod_type]
  unfold conditionalEntropy
  rw [Fintype.sum_prod_type,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have hL : 0≤L w := Finset.sum_nonneg fun a _=>marginal_nonneg (j w) (hj w) a
  have h0 (a : A) : marginal (fun (wa : W×A) b=>j wa.1 wa.2 b) (w,a)=marginal (j w) a := rfl
  rw [hmass]
  simp only [h0]
  rcases hL.eq_or_lt with hz|hp
  · have hzero (a : A) : marginal (j w) a=0 := by
      refine le_antisymm ?_ (marginal_nonneg (j w) (hj w) a)
      have h : marginal (j w) a≤L w := Finset.single_le_sum
        (fun k _=>marginal_nonneg (j w) (hj w) k) (Finset.mem_univ a)
      exact h.trans hz.ge
    change L w * entropy _ = L w * entropy _ + ∑ a,marginal (j w) a*entropy _
    simp [←hz,hzero]
  · let J (a : A) (b : B) := j w a b/L w
    have hJ (a : A) (b : B) : 0≤J a b := div_nonneg (hj w a b) hp.le
    have hm (a : A) : marginal J a=marginal (j w) a/L w := by
      unfold marginal J
      simp only [div_eq_mul_inv,Finset.sum_mul]
    have hc (a : A) : FiniteEntropyChain.cond J a=FiniteEntropyChain.cond (j w) a := by
      funext b
      change (j w a b / L w) / marginal J a = j w a b / marginal (j w) a
      rw [hm,div_div_div_cancel_right₀ hp.ne']
    have hchain := entropy_joint_chain J hJ
    simp_rw [hc] at hchain
    rw [show marginal J=(fun a=>marginal (j w) a/L w) from funext hm] at hchain
    have h₁ : FiniteEntropyChain.cond (fun w (ab : A×B)=>j w ab.1 ab.2) w =
        fun ab : A×B=>J ab.1 ab.2 := by
      funext ab
      change j w ab.1 ab.2/marginal (fun w (ab : A×B)=>j w ab.1 ab.2) w=_
      rw [hmass]
    have h₂ : FiniteEntropyChain.cond (fun w a=>marginal (j w) a) w =
        fun a=>marginal (j w) a/L w := rfl
    have h₃ (a : A) : FiniteEntropyChain.cond (fun (wa : W×A) b=>j wa.1 wa.2 b) (w,a) =
        FiniteEntropyChain.cond (j w) a := rfl
    have hsame : marginal (fun w a=>marginal (j w) a) w=L w := rfl
    rw [h₁,h₂,hchain,mul_add,hsame]
    simp_rw [h₃,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [←mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem conditionalEntropy_pair_marginal (j : W→A→B→ℝ) (hj : ∀ w a b,0≤j w a b) :
    conditionalEntropy (fun w b=>column (j w) b) ≤
      conditionalEntropy (fun w (ab : A×B)=>j w ab.1 ab.2) := by
  unfold conditionalEntropy
  apply Finset.sum_le_sum
  intro w _
  let L := total (j w)
  have hm₁ : marginal (fun w b=>column (j w) b) w=L := by
    unfold L total marginal column
    exact Finset.sum_comm
  have hm₂ : marginal (fun w (ab : A×B)=>j w ab.1 ab.2) w=L := by
    unfold L total marginal
    rw [Fintype.sum_prod_type]
  rw [hm₁,hm₂]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun a _=>marginal_nonneg (j w) (hj w) a)
  let J (a : A) (b : B) := j w a b/L
  have hL : 0≤L := Finset.sum_nonneg fun a _=>marginal_nonneg (j w) (hj w) a
  have H := entropy_marginal_le_joint (fun b a=>J a b) (fun b a=>div_nonneg (hj w a b) hL)
  rw [flipped_joint_entropy_eq] at H
  have he₁ : FiniteEntropyChain.cond (fun w b=>column (j w) b) w=marginal (fun b a=>J a b) := by
    funext b
    change column (j w) b/marginal (fun w b=>column (j w) b) w=_
    rw [hm₁]
    unfold J column marginal
    simp only [div_eq_mul_inv,Finset.sum_mul]
  have he₂ : FiniteEntropyChain.cond (fun w (ab : A×B)=>j w ab.1 ab.2) w=
      fun ab : A×B=>J ab.1 ab.2 := by
    funext ab
    change j w ab.1 ab.2/marginal (fun w (ab : A×B)=>j w ab.1 ab.2) w=_
    rw [hm₂]
  rwa [←he₁,←he₂] at H

theorem fine_given_prefix_le_coarse_plus_refined (j : W→A→B→ℝ) (hj : ∀ w a b,0≤j w a b) :
    conditionalEntropy (fun w b=>column (j w) b) ≤
      conditionalEntropy (fun w a=>marginal (j w) a) +
        conditionalEntropy (fun (wa : W×A) b=>j wa.1 wa.2 b) := by
  rw [←conditionalEntropy_chain j hj]
  exact conditionalEntropy_pair_marginal j hj

end MultiplicativeConvolutions.FiniteEntropyRefinement
