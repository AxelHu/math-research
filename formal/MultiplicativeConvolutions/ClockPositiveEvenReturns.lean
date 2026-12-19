import MultiplicativeConvolutions.ClockEvenTorusReturns
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Replace the common diagonal time by a large, positive, even
number of occurrences of every actual signed clock letter. -/
noncomputable section
namespace MultiplicativeConvolutions.ClockPositiveEvenReturns
open MultiplicativeConvolutions.ClockEvenTorusReturns
open scoped Classical BigOperators

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]

def coefficient (d : ∀ i,Fin (n i)→ℝ) (j : Σ i,Fin (n i)) : ℝ :=
  ((n j.1:ℝ)*d j.1 j.2)⁻¹

omit [Fintype I] in
theorem coefficient_pos (d : ∀ i,Fin (n i)→ℝ) (hd : ∀ i j,0<d i j)
    (j : Σ i,Fin (n i)) : 0<coefficient d j := by
  unfold coefficient
  apply inv_pos.mpr
  exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (n j.1))) (hd _ _)

omit [Fintype I] in
theorem coefficient_sum (d : ∀ i,Fin (n i)→ℝ) (hd : ∀ i j,0<d i j) (i : I) :
    (∑ j,coefficient d ⟨i,j⟩*d i j)=1 := by
  have hc : (n i:ℝ)≠0 := by exact_mod_cast NeZero.ne (n i)
  have he (j : Fin (n i)) : coefficient d ⟨i,j⟩*d i j=(n i:ℝ)⁻¹ := by
    unfold coefficient
    field_simp [(hd i j).ne']
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hc]

theorem positive_even_common_returns (d : ∀ i,Fin (n i)→ℝ) (hd : ∀ i j,0<d i j)
    {ε : ℝ} (hε : 0<ε) (B : ℕ) :
    ∃ m : ℕ,B≤m ∧ ∃ k : ∀ i,Fin (n i)→ℕ,
      (∀ i j,B≤k i j ∧ Even (k i j)) ∧
      (∀ i, |(∑ j,(k i j:ℝ)*d i j)-(m:ℝ)| ≤ ε*(∑ j,d i j)) := by
  have h (j : Σ i,Fin (n i)) : ∃ l : ℕ, (B:ℝ)+ε<(l:ℝ)*coefficient d j := by
    have hp := coefficient_pos d hd j
    obtain ⟨l,hl⟩ := exists_nat_gt (((B:ℝ)+ε)/coefficient d j)
    exact ⟨l,(div_lt_iff₀ hp).mp hl⟩
  choose L hL using h
  let K := max B (Finset.univ.sup L)
  obtain ⟨m,hm,q,hq⟩ := late_even_torus_returns (coefficient d) hε K
  have qpos (j : Σ i,Fin (n i)) : 0≤q j := by
    have hLm : L j≤m :=
      (Finset.le_sup (f:=L) (Finset.mem_univ j)).trans ((le_max_right _ _).trans hm)
    have hb : (B:ℝ)+ε<(m:ℝ)*coefficient d j :=
      (hL j).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hLm) (coefficient_pos d hd j).le)
    have hv := (abs_lt.mp (hq j)).2
    exact_mod_cast (show (0:ℝ)≤(q j:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) B])
  let k (i : I) (j : Fin (n i)) := 2*(q ⟨i,j⟩).toNat
  have kq (i : I) (j : Fin (n i)) : (k i j:ℝ)=2*(q ⟨i,j⟩:ℝ) := by
    have he : ((q ⟨i,j⟩).toNat:ℝ)=(q ⟨i,j⟩:ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (qpos ⟨i,j⟩))
    simp only [k,Nat.cast_mul,Nat.cast_ofNat,he]
  refine ⟨m,(le_max_left _ _).trans hm,k,?_,?_⟩
  · intro i j
    refine ⟨?_,⟨(q ⟨i,j⟩).toNat,by simp [k,two_mul]⟩⟩
    have hLm : L ⟨i,j⟩≤m :=
      (Finset.le_sup (f:=L) (Finset.mem_univ _)).trans ((le_max_right _ _).trans hm)
    have hb : (B:ℝ)+ε<(m:ℝ)*coefficient d ⟨i,j⟩ :=
      (hL ⟨i,j⟩).trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hLm)
        (coefficient_pos d hd ⟨i,j⟩).le)
    have hv := (abs_lt.mp (hq ⟨i,j⟩)).2
    have hBK : (B:ℝ)≤(k i j:ℝ) := by rw [kq]; linarith
    exact_mod_cast hBK
  · intro i
    have hcoef : (∑ j,(m:ℝ)*coefficient d ⟨i,j⟩*d i j)=m := by
      simp_rw [mul_assoc (m:ℝ)]
      rw [←Finset.mul_sum,coefficient_sum d hd i,mul_one]
    have ht : ((∑ j,(k i j:ℝ)*d i j)-(m:ℝ)) =
        ∑ j,((k i j:ℝ)-(m:ℝ)*coefficient d ⟨i,j⟩)*d i j := by
      simp only [sub_mul,Finset.sum_sub_distrib,hcoef]
    rw [ht,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>?_ )
    rw [abs_mul,abs_of_pos (hd i j),kq,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hq ⟨i,j⟩).le (hd i j).le

end MultiplicativeConvolutions.ClockPositiveEvenReturns
