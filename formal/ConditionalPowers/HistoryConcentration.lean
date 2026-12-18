import ConditionalPowers.Histories
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exponential concentration of predictable tests on finite histories.
The test may be chosen from the current history (or the fixed final
cell). Successive trials need not be independent. -/
noncomputable section
namespace ConditionalPowers.HistoryConcentration
open Finset Real
variable {ι : Type*} [Fintype ι]

def bit (x : Bool) : ℝ := if x then 1 else 0

theorem marked_step (K : ι→ℝ) (m : ι→Bool) {q t : ℝ} (ht : 0≤t)
    (hK : ∑ i,K i≤1) (hq : (∑ i with m i,K i)≤q) :
    (∑ i,K i*exp (t*bit (m i))) ≤ 1+q*(exp t-1) := by
  have H (i : ι) : K i*exp (t*bit (m i)) =
      K i+(if m i then K i else 0)*(exp t-1) := by
    cases m i
    · simp [bit]
    · simp [bit]; ring
  simp_rw [H]
  rw [sum_add_distrib,← sum_mul,← sum_filter]
  exact add_le_add hK (mul_le_mul_of_nonneg_right hq (by simpa using Real.exp_monotone ht))
theorem marked_tail (p cnt : ℕ→ι→ℝ) (K : ℕ→ι→ι→ℝ) (m : ℕ→ι→ι→Bool)
    (hp : ∀ n i,0≤p n i) (hK : ∀ n i, ∑ j,K n i j≤1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hcnt : ∀ n i j, K n i j≠0 → cnt (n+1) j-cnt n i=bit (m n i j))
    (h0 : ∑ i,p 0 i≤1)
    (hz : ∀ i, cnt 0 i=0) {q t τ : ℝ} (ht : 0≤t)
    (hq : ∀ n i, (∑ j with m n i j,K n i j)≤q)
    (n : ℕ) :
    (∑ i with τ*n≤cnt n i,p n i) ≤ exp (((q*(exp t-1))-t*τ)*n) := by
  classical
  let α := q*(exp t-1)
  have hstep (k : ℕ) (i : ι) :
      ∑ j,K k i j*exp (t*cnt (k+1) j-t*cnt k i)≤exp α := by
    calc
      _ = ∑ j,K k i j*exp (t*bit (m k i j)) := by
        apply sum_congr rfl
        intro j _
        by_cases hj : K k i j=0
        · simp [hj]
        · rw [← mul_sub,hcnt k i j hj]
      _ ≤ 1+α := marked_step (K k i) (m k i) ht (hK k i) (hq k i)
      _ ≤ exp α := by simpa [add_comm] using (Real.add_one_le_exp α)
  have H := path_information p (fun k i=>t*cnt k i) K (exp_pos α).le hp
    (by simpa only [hz,mul_zero,exp_zero,mul_one] using h0) hrec hstep n
  refine (filtered_paths (p n) (fun i=>t*cnt n i) (hp n)
    (univ.filter (fun i=>τ*n≤cnt n i)) (a:=t*(τ*n))
    (fun i hi=>mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 ht) H).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

/-- A conditional test may be activated after seeing the past.
False positives are counted only when the test is active. -/
theorem predictable_miss_tail (p d b : ℕ→ι→ℝ) (K : ℕ→ι→ι→ℝ)
    (act : ℕ→ι→Bool) (miss : ℕ→ι→ι→Bool)
    (hp : ∀ n i,0≤p n i) (hK : ∀ n i, ∑ j,K n i j≤1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hd : ∀ n i j, K n i j≠0 → d (n+1) j-d n i=bit (act n i))
    (hb : ∀ n i j, K n i j≠0 → b (n+1) j-b n i=bit (miss n i j))
    (hno : ∀ n i j, act n i=false → miss n i j=false)
    (h0 : ∑ i,p 0 i≤1) (hinit : ∀ i, d 0 i=0 ∧ b 0 i=0)
    {q t γ : ℝ} (hq₀ : 0≤q) (ht : 0≤t)
    (hmiss : ∀ n i, act n i=true → (∑ j with miss n i j,K n i j)≤q)
    (hδ : 0≤t/2-log (1+q*(exp t-1))) (n : ℕ) :
    (∑ i with γ*n≤d n i ∧ d n i/2≤b n i,p n i) ≤
        exp (-(t/2-log (1+q*(exp t-1)))*γ*n) := by
  classical
  let Q := 1+q*(exp t-1)
  have hQ : 0<Q := by
    have hExp : 0≤exp t-1 := by simpa using Real.exp_monotone ht
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hq₀ hExp)
  let α := log Q
  let z (k : ℕ) (i : ι) := t*b k i-α*d k i
  have hstep (k : ℕ) (i : ι) :
      ∑ j,K k i j*exp (z (k+1) j-z k i)≤1 := by
    have he (j : ι) (hj : K k i j≠0) :
      z (k+1) j-z k i=t*bit (miss k i j)-α*bit (act k i) := by
      dsimp only [z]
      rw [show ∀ x y a c : ℝ, t*x-α*a-(t*y-α*c)=t*(x-y)-α*(a-c) from by
        intros;ring,hd k i j hj,hb k i j hj]
    calc
      _ = (∑ j,K k i j*exp (t*bit (miss k i j)))*exp (-α*bit (act k i)) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        by_cases hj : K k i j=0
        · simp [hj]
        · rw [he j hj,sub_eq_add_neg,exp_add,neg_mul,mul_assoc]
      _ ≤ _ := by
        cases hAct : act k i
        · have hm (j : ι) : miss k i j=false := hno k i j hAct
          simpa only [hAct,hm,bit,Bool.false_eq_true,if_false,mul_zero,exp_zero,mul_one] using hK k i
        · have H := marked_step (K k i) (miss k i) ht (hK k i) (hmiss k i hAct)
          calc
            _ ≤ Q*exp (-α*bit true) := mul_le_mul_of_nonneg_right H (exp_pos _).le
            _ = 1 := by rw [show bit true=1 by rfl,mul_one,exp_neg,exp_log hQ,mul_inv_cancel₀ hQ.ne']
  have H := path_information p z K zero_le_one hp
    (by simpa only [z, (hinit _).1,(hinit _).2,mul_zero,sub_zero,exp_zero,mul_one] using h0)
    hrec hstep n
  have hEvt (i : ι) (hi : i∈univ.filter (fun i=>γ*n≤d n i ∧ d n i/2≤b n i)) :
      (t/2-α)*γ*n≤z n i := by
    have h := (mem_filter.mp hi).2
    calc
      _ = (t/2-α)*(γ*n) := by ring
      _ ≤ (t/2-α)*d n i := mul_le_mul_of_nonneg_left h.1 hδ
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left h.2 ht
        dsimp only [z]
        linarith
  refine (filtered_paths (p n) (z n) (hp n) _ hEvt H).trans_eq ?_
  simp only [one_pow,one_mul]
  congr 1
  ring

theorem mark_log_margin {q τ : ℝ} (hτ : 0<τ) (hq : q≤τ/2) :
    0<log 2*τ-q*(exp (log 2)-1) := by
  have H := log_lt_sub_one_of_pos (x:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)
  rw [log_inv] at H
  have h : (1:ℝ)/2<log 2 := by linarith
  rw [exp_log (by norm_num : (0:ℝ)<2)]
  nlinarith only [mul_pos (sub_pos.mpr h) hτ,hq]

theorem deficient_log_margin : 0<log 2 / 2-log (1+(1:ℝ)/4*(exp (log 2)-1)) := by
  rw [exp_log (by norm_num : (0:ℝ)<2)]
  have h := strictMonoOn_log (show (5/4:ℝ)^2∈Set.Ioi 0 by norm_num)
    (show (2:ℝ)∈Set.Ioi 0 by norm_num) (show (5/4:ℝ)^2<2 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h ⊢
  linarith

end ConditionalPowers.HistoryConcentration
