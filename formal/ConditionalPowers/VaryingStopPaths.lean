import ConditionalPowers.PredictableHoeffding
import ConditionalPowers.PredictableNetCap
import Mathlib.Tactic
noncomputable section
open Real Finset
namespace ConditionalPowers.VaryingStopPaths
variable {I : ℕ→Type*} [∀ n,Fintype (I n)]
/-- Allow different actual word types at different stops. Only strictly
earlier levels need a one-block estimate; the last incomplete interval
is not charged a fictitious entropy gain. -/
theorem path (p z : ∀ n,I n→ℝ) (K : ∀ n,I n→I (n+1)→ℝ) {B : ℝ} (hB : 0≤B)
    (hp : ∀ n i,0≤p n i) (h0 : ∑ i,p 0 i*exp (z 0 i)≤1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j) (N : ℕ)
    (hc : ∀ n<N,∀ i, ∑ j,K n i j*exp (z (n+1) j-z n i)≤B) :
    ∑ i,p N i*exp (z N i)≤B^N := by
  induction N with
  | zero => simpa using h0
  | succ N ih =>
    have H := ih (fun n hn=>hc n (Nat.lt_succ_of_lt hn))
    simp_rw [hrec N,sum_mul]
    rw [sum_comm,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right H hB)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc N (Nat.lt_succ_self _) i) (mul_nonneg (hp N i) (exp_pos _).le))
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    rw [show ∀ a b c d : ℝ,a*b*(c*d)=a*c*(b*d) from by intros;ring,←exp_add,add_sub_cancel]

variable [∀ n,MeasurableSpace (I n)] [∀ n,MeasurableSingletonClass (I n)]
open CopyHoeffding
/-- One-sided concentration on the finite tower, for observations depending
on the entire actual past. Difference bounds matter on true edges only. -/
theorem centered (p z : ∀ n,I n→ℝ) (K x : ∀ n,I n→I (n+1)→ℝ)
    (hp : ∀ n i,0≤p n i) (hK : ∀ n i j,0≤K n i j) (hK1 : ∀ n i,∑ j,K n i j=1)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hinit : ∑ i,p 0 i≤1) (hz0 : ∀ i,z 0 i=0) (N : ℕ)
    (hi : ∀ n<N,∀ i j,K n i j≠0 → z (n+1) j-z n i=x n i j)
    (hm : ∀ n<N,∀ i,∑ j,K n i j*x n i j=0)
    {D δ : ℝ} (hD : 0<D) (hδ : 0≤δ) (hx : ∀ n<N,∀ i j,K n i j≠0 → |x n i j|≤D) :
    (∑ i with δ*N≤z N i,p N i)≤exp (-(δ^2/(2*D^2))*N) := by
  classical
  let t := δ/D^2
  let ε := D^2*t^2/2
  have ht : 0≤t := div_nonneg hδ (sq_nonneg _)
  have hs (n) (hn:n<N) (i:I n) : ∑ j,K n i j*exp (t*z (n+1) j-t*z n i)≤exp ε := by
    let v (j : I (n+1)) := if K n i j=0 then 0 else x n i j
    have hv (j) : |v j|≤D := by by_cases e:K n i j=0 <;> simp [v,e,hD.le,hx n hn i j]
    have hm' : ∑ j,K n i j*v j=0 := by
      rw [←hm n hn i]
      exact sum_congr rfl fun j _=>by by_cases e:K n i j=0 <;> simp [v,e]
    refine le_trans ?_ (one_copy_mgf (K n i) v (hK n i) (hK1 n i) hm' hD.le hv (t:=t))
    apply le_of_eq
    exact sum_congr rfl fun j _=>by
      by_cases e:K n i j=0
      · simp [e]
      · rw [←mul_sub,hi n hn i j e]
        simp [v,e]
  have H := path p (fun n i=>t*z n i) K (exp_nonneg ε) hp
    (by simpa only [hz0,mul_zero,exp_zero,mul_one] using hinit) hrec N hs
  have HH := ConditionalPowers.filtered_paths (p N) (fun i=>t*z N i) (hp N)
    (univ.filter (fun i=>δ*N≤z N i)) (a:=t*(δ*N))
    (fun i hi'=>mul_le_mul_of_nonneg_left (mem_filter.mp hi').2 ht) H
  refine HH.trans_eq ?_
  rw [←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  dsimp only [ε,t]
  field_simp
  ring
#print axioms centered
end ConditionalPowers.VaryingStopPaths
