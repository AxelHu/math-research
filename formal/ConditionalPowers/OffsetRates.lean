import ConditionalPowers.Offsets
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The finite union over offsets and reduction of the orbit-level
losses to one retained-convolution power. -/
noncomputable section
namespace ConditionalPowers.OffsetRates
open Real Finset
variable {I J : Type*} [Fintype I] [Fintype J]

theorem cover_offset_mass (p : I→ℝ) (hp : ∀ i,0≤p i) (E : Finset I)
    (G : J→Finset I) (hG : ∀ i∈E,∃ j,i∈G j) {B : ℝ}
    (hB : ∀ j,(∑ i∈G j,p i)≤B) :
    (∑ i∈E,p i)≤(Fintype.card J:ℝ)*B := by
  classical
  have h (i : I) :
      (if i∈E then p i else 0)≤∑ j, if i∈G j then p i else 0 := by
    have h0 (j : J) : 0≤(if i∈G j then p i else 0) := by split <;> simp [hp]
    by_cases hi : i∈E
    · obtain ⟨j,hj⟩ := hG i hi
      rw [if_pos hi]
      refine le_trans ?_ (Finset.single_le_sum (fun j _=>h0 j) (Finset.mem_univ j))
      rw [if_pos hj]
    · rw [if_neg hi]
      exact Finset.sum_nonneg fun j _=>h0 j
  calc
    _ = ∑ i,if i∈E then p i else 0 := by
      rw [← Finset.sum_filter,Finset.filter_univ_mem]
    _ ≤ ∑ i, ∑ j, if i∈G j then p i else 0 := Finset.sum_le_sum fun i _=>h i
    _ = ∑ j, ∑ i∈G j,p i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter,Finset.filter_univ_mem]
    _ ≤ ∑ _j : J,B := Finset.sum_le_sum fun j _=>hB j
    _ = _ := by simp [nsmul_eq_mul]

theorem offset_bound_exponent (n m : ℕ) {N h L γ η C Jtime : ℝ}
    (hN : 0≤N) (hh : 0<h) (hC : 1≤C) (hJ : 0<Jtime) (hη : 0<η)
    (hγ : 0≤γ) (hLam : 0≤L-η/3)
    (hn : (n:ℝ)≤N/h) (hm : (1-2*γ)*N/h-1≤m)
    (hLoss : log C/(h*Jtime)<η/4) (hMargin : 2*L*γ<η/4) :
    C^(n+1) * (exp (-(h*Jtime)*(L-η/3)))^m ≤
      C*exp ((h*Jtime)*(L-η/3))*exp (-(N*Jtime)*(L-η)) := by
  have hC' : 0<C := by linarith
  have hlog : 0≤log C := log_nonneg hC
  have h₂ := offset_cost (l:=L) (γ:=γ) (η:=η)
    (loss:=log C/(h*Jtime)) hη hγ hMargin hLoss
  have h₃ := mul_le_mul_of_nonneg_right h₂.le (mul_nonneg hN hJ.le)
  have h₄ := mul_le_mul_of_nonneg_right hn hlog
  have h₅ := mul_le_mul_of_nonneg_right hm (mul_nonneg (mul_nonneg hh.le hJ.le) hLam)
  have heC : (N/h)*log C = N*Jtime*(log C/(h*Jtime)) := by field_simp
  have heM : ((1-2*γ)*N/h-1)*((h*Jtime)*(L-η/3)) =
      N*Jtime*((L-η/3)*(1-2*γ))-(h*Jtime)*(L-η/3) := by
    field_simp
  rw [heC] at h₄
  rw [heM] at h₅
  rw [pow_succ,mul_comm (C^n) C,← exp_log hC',← exp_nat_mul,exp_log hC',← exp_nat_mul]
  simp only [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hC'.le
  apply exp_le_exp.mpr
  nlinarith only [h₃,h₄,h₅]

end ConditionalPowers.OffsetRates
