import ConditionalPowers.StoppedHistoryTests
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real
open scoped Classical
namespace ConditionalPowers.ActualOffsetPotential
open StoppedHistoryTests
variable {V:ℕ→Type*} [∀ n,Fintype (V n)]
def count (par:∀ n,V (n+1)→V n) (g:∀ n,V n→Bool):(n:ℕ)→V n→ℕ
  | 0,_=>0
  | n+1,j=>count par g n (par n j)+(if g n (par n j) then 1 else 0)

/-- Iterate on actual heterogeneous stopping words (or tuples of them).
The extra endpoint prefactor is applied only once, and the number of
favorable steps need only exceed a *real* threshold. -/
theorem tilted (par:∀ n,V (n+1)→V n) (g:∀ n,V n→Bool) (p H:∀ n,V n→ℝ)
    (N:ℕ) (C ell:ℝ) (hC:0≤C) (hell:0≤ell) (hp:∀ n i,0≤p n i) (hH:∀ n i,0≤H n i)
    (h₀:(∑ i,p 0 i*H 0 i)≤1)
    (hstep:∀ n<N,∀ i,(∑ j with par n j=i,p (n+1) j*H (n+1) j)≤
      C*exp (-ell*(if g n i then 1 else 0))*p n i*H n i)
    (m A:ℝ) (hA:0≤A) (F:V N→ℝ) (hF':∀ i,F i≤A*H N i) :
    (∑ i with m≤(count par g N i:ℝ),p N i*F i)≤A*C^N*exp (-ell*m) := by
  let w:=fun n i=>exp (ell*(count par g n i:ℝ))
  have bound (n:ℕ) (hn:n≤N):(∑ i,p n i*H n i*w n i)≤C^n:=by
    induction n with
    | zero=>simpa only [w,count,Nat.cast_zero,mul_zero,exp_zero,mul_one,pow_zero] using h₀
    | succ n ih=>
      have eq (j:V (n+1)):w (n+1) j=w n (par n j)*exp (ell*(if g n (par n j) then 1 else 0)):=by
        dsimp only [w,count];rw [Nat.cast_add,mul_add,exp_add];split <;> simp
      simp_rw [eq]
      rw [grouped (par n) (fun i j=>p (n+1) j*H (n+1) j*(w n i*exp (ell*(if g n i then 1 else 0))))]
      simp_rw [←sum_mul]
      have h (i:V n): (∑ j with par n j=i,p (n+1) j*H (n+1) j)*(w n i*exp (ell*(if g n i then 1 else 0))) ≤ C*(p n i*H n i*w n i) := by
        refine (mul_le_mul_of_nonneg_right (hstep n (by omega) i) (mul_nonneg (exp_pos _).le (exp_pos _).le)).trans_eq ?_
        let a:ℝ:=if g n i then 1 else 0
        change C*exp (-ell*a)*p n i*H n i*(w n i*exp (ell*a))=_
        have hneg:exp (-ell*a)*exp (ell*a)=1:=by rw [←exp_add];ring_nf;simp
        calc
          _ = C*(p n i*H n i*w n i)*(exp (-ell*a)*exp (ell*a)):=by ring
          _ = _:=by rw [hneg,mul_one]
      calc
        _ ≤ ∑ i,C*(p n i*H n i*w n i):=sum_le_sum fun i _=>h i
        _ ≤ C*C^n:=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (ih (by omega)) hC
        _ = _:=by ring
  let S:=univ.filter (fun i:V N=>m≤(count par g N i:ℝ))
  have tr:(∑ i∈S,p N i*H N i)≤C^N*exp (-ell*m):=by
    have hh:=ConditionalPowers.filtered_paths (fun i=>p N i*H N i) (fun i=>ell*(count par g N i:ℝ)) (fun i=>mul_nonneg (hp _ _) (hH _ _)) S
      (fun i hi=>mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 hell) (bound N le_rfl)
    simpa only [neg_mul] using hh
  calc
    _ ≤ ∑ i∈S,A*(p N i*H N i):=sum_le_sum (fun i _=>(mul_le_mul_of_nonneg_left (hF' i) (hp _ _)).trans_eq (by ring))
    _ ≤ A*(C^N*exp (-ell*m)):=by rw [←mul_sum];exact mul_le_mul_of_nonneg_left tr hA
    _ = _:=by ring
#print axioms tilted
end ConditionalPowers.ActualOffsetPotential
