import MultiplicativeConvolutions.FiniteEntropyChain

/-! The exact uniform upper bound on finite Shannon entropy, and
the conditional entropy cost of bounded lists, via log t ≤ t - 1. -/
noncomputable section
namespace MultiplicativeConvolutions.FiniteEntropyCapacity
open Set Finset
open MultiplicativeConvolutions.FiniteEntropyChain
open scoped Classical

variable {A : Type*} [Fintype A]

theorem entropyTerm_le_log_capacity {p C : ℝ} (hp : 0≤p) (hC : 0<C) :
    entropyTerm p-p*Real.log C≤1/C-p := by
  rcases hp.eq_or_lt with hp0 | hp0
  · simp [←hp0,entropyTerm,hC.le]
  have hP : 0<C*p := mul_pos hC hp0
  have H := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hP)) hp0.le
  rw [Real.log_inv,Real.log_mul hC.ne' hp0.ne'] at H
  have hh : p*((C*p)⁻¹-1)=1/C-p := by field_simp
  rw [hh] at H
  have he : entropyTerm p-p*Real.log C=p*(-(Real.log C+Real.log p)) := by
    unfold entropyTerm
    ring
  rwa [he]

theorem entropy_le_log_supported (p : A→ℝ) (hp : ∀ a,0≤p a)
    (hm : ∑ a,p a=1) (s : Finset A) (hs : ∀ a, a∉s→p a=0) :
    entropy p≤Real.log s.card := by
  have hMass : ∑ a∈s,p a=1 := by
    rw [Finset.sum_subset (Finset.subset_univ s) (fun a _ ha=>hs a ha),hm]
  have hs0 : s.Nonempty := by
    by_contra! hn
    rw [hn,Finset.sum_empty] at hMass
    exact zero_ne_one hMass
  have hc : 0<(s.card:ℝ) := by exact_mod_cast hs0.card_pos
  have H := Finset.sum_le_sum (s:=s) (fun a _=>entropyTerm_le_log_capacity (hp a) hc)
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hMass,one_mul,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,hMass,mul_one_div_cancel hc.ne',sub_self] at H
  have hF : (∑ a∈s,entropyTerm (p a))=entropy p := by
    unfold entropy
    exact Finset.sum_subset (Finset.subset_univ s) (fun a _ ha=>by simp [hs a ha,entropyTerm])
  rw [hF] at H
  exact sub_nonpos.mp H

theorem cond_entropy_le_log_of_lists {B : Type*} [Fintype B]
    (j : A→B→ℝ) (hj : ∀ a b,0≤j a b)
    (hMass : ∑ a,marginal j a=1) (s : A→Finset B)
    (hs : ∀ a b,b∉s a→j a b=0) {C : ℕ} (hC : ∀ a,(s a).card≤C) :
    (∑ a,marginal j a*entropy (cond j a))≤Real.log C := by
  calc
    _ ≤ ∑ a,marginal j a*Real.log C := by
      apply Finset.sum_le_sum
      intro a _
      rcases (marginal_nonneg j hj a).eq_or_lt with h0|hh
      · simp [←h0]
      · have hp : (s a).Nonempty := by
          by_contra! hn
          have hi : ∑ b,cond j a b=0 := by
            have hEmpty : s a=∅ := hn
            simp [FiniteEntropyChain.cond,show ∀ b,j a b=0 from fun b=>hs a b (by simp [hEmpty])]
          linarith only [hi,cond_sum j a hh]
        have hlog : Real.log (s a).card≤Real.log C :=
          Real.log_le_log (by exact_mod_cast hp.card_pos) (by exact_mod_cast hC a)
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hlog) hh.le
        exact entropy_le_log_supported (cond j a) (cond_nonneg j hj a) (cond_sum j a hh)
          (s a) (fun b h=>by simp [FiniteEntropyChain.cond,hs a b h])
    _ = _ := by rw [←Finset.sum_mul,hMass,one_mul]

end MultiplicativeConvolutions.FiniteEntropyCapacity
