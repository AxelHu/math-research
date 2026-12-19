import MultiplicativeConvolutions.BlockLabelMultiplicity

/-! The total price of revealing the first K block-labels and spare
bits is at most K times (k log 4 + sum m_i log(h+1)). The constant
does not grow with h and the bound does not presume identical arms. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualBlockSmallLabelCost
open Finset
open MultiplicativeConvolutions.BlockLabelMultiplicity
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {h : ℕ}

theorem price (s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) (hh : 1<h) (K : ℕ) :
    Real.log (Fintype.card (∀ j : Σ _ : I,Fin K,Letter (s j.1) (u j.1) (v j.1) hh))+
       Real.log (Fintype.card ((Σ _ : I,Fin K)→Bool))≤
    (K:ℝ)*((Fintype.card I:ℝ)*Real.log 4+(∑ i,(m i:ℝ))*Real.log ((h:ℝ)+1)) := by
  let l (i : I) := Fintype.card (Letter (s i) (u i) (v i) hh)
  have hl (i) : 0<l i := Fintype.card_pos_iff.mpr ⟨observed (s i) (u i) (v i) hh 0⟩
  have hb (i) : Real.log (l i)≤Real.log 2+(m i:ℝ)*Real.log ((h:ℝ)+1) := by
    have he := Real.log_le_log (Nat.cast_pos.mpr (hl i) : (0:ℝ)<l i)
      (Nat.cast_le.mpr (card_labels (s i) (u i) (v i) hh) : (l i:ℝ)≤↑(2*(h+1)^m i))
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_mul (by norm_num : (2:ℝ)≠0)
      (pow_ne_zero _ (by positivity : (h:ℝ)+1≠0)),Real.log_pow] using he
  have hh₀ : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  have hi := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hb i)
  have hcard : Fintype.card (∀ j : Σ _ : I,Fin K,Letter (s j.1) (u j.1) (v j.1) hh)=∏ i,(l i)^K := by
    rw [Fintype.card_pi,Fintype.prod_sigma];apply Finset.prod_congr rfl;intro i _;change (∏ _j : Fin K,l i)=(l i)^K;rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hbits : Fintype.card ((Σ _ : I,Fin K)→Bool)=2^(Fintype.card I*K) := by simp [Nat.mul_comm]
  rw [hcard,hbits,Nat.cast_prod,Real.log_prod (fun i _=>by exact_mod_cast pow_ne_zero K (hl i).ne')]
  simp only [Nat.cast_pow,Real.log_pow,←Finset.mul_sum,Nat.cast_ofNat,Nat.cast_mul,hh₀]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.sum_mul] at hi
  nlinarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) K)]
end MultiplicativeConvolutions.ActualBlockSmallLabelCost
